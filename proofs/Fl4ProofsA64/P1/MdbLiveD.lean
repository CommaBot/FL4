/-
P1 (aarch64, gen 76): **the debug-list and yield-link symmetry beside `SysL`; the incoming-link parts of the TCB / SC
finalisers; the untyped arm of `decode_invocation` on `SysL`** (Architect ruling of 2026-11-28 13:18Z / 13:39Z,
confirmation of 14:44Z).

* **`DbgS T Cs s`** (flat, l4v `sym_refs` for the debug list FL4 keeps per core): a TCB's `debug_next` names it back as
  its `debug_prev` and conversely; a core's `DEBUG_TCBS` head has `debug_prev` null and that core as its affinity;
  a list successor has its predecessor's affinity. Sources: `crates/fl4-core/src/objects.rs` `debug_append` /
  `debug_remove` (the only writers of the links, with `smp::migrate_tcb`'s remove / set affinity / append and boot's
  `init_core_state` appends; `create_object` appends a zeroed TCB, affinity 0). `DbgTz` (QueueObjs) gives only the
  typing.
* **`YieldS T Scs s`** (flat, beside QueueObjs' `BndS`; l4v `sym_refs` for `sc_yield_from` / `tcb_yield_to`): an SC's
  `YIELD_FROM` names a TCB whose `YIELD_TO` is the SC, and conversely. Sources: `schedcontext.rs` `yield_switches`
  (sets both, after `decode_yield_to` checked `ct.yield_to == 0` and `yield_to` completed the SC's old yielder) and
  `cancel_yield_to` (clears both). `YT` gives only the typing.
* **`SymL st H Cs s`** := `DbgS ∧ YieldS` over the heap's TCBs / SCs, a record beside `SysL` (not inside: the creation
  facts of gen 75 (`DbgV`) record the debug links only up to "old or new", which does not give the symmetry of the
  new TCBs' links, so `untyped.decode.sysL` does not carry `DbgS` for free; see the handoff).
  `SymL.empty` (no links), **`SymL.ag`** (every liveness word and every affinity word agrees, MdbLiveC's `LiveAg`),
  **`aff_cnW`** (the CNode decode's words `CnW` miss the affinity words).
* **Clearing lemmas** (what the finalisers' incoming-link clauses need): `DbgS.notIn` (a TCB with both debug links
  null that heads no list is on no debug list, `¬ DbgIn`), `YieldS.notInT` / `YieldS.notInS` (a TCB with `YIELD_TO`
  null is no SC's `YIELD_FROM`; an SC with `YIELD_FROM` null is no TCB's `YIELD_TO`).
* **`objects.debug_remove.sym`**: `debug_remove t` (affinity a core) keeps `DbgS` and leaves `t` with both links null
  and heading no list, so with `DbgS.notIn` it is on no debug list (the TCB finaliser's `DbgIn` clause).
  **`schedcontext.cancel_yield_to.sym`**: keeps `YieldS`, leaves `YIELD_TO t` null and the old SC's `YIELD_FROM`
  null, every other yield link kept (the TCB finaliser's `YIELD_TO` / incoming `YIELD_FROM` clauses through
  `suspend`, and, through `complete_yield_to`, the SC finaliser's `YIELD_FROM` / incoming `YIELD_TO` clauses).
* Tops: **`syscall.decode_invocation.untyped_sysL`** (the untyped arm of `decode_invocation`: MdbLiveU's
  `untyped.decode.sysL`), **`syscall.decode_invocation.cnode_symL`** (CNode Copy / Mint / Move / Mutate / Rotate keep
  `SysL ∧ SymL`).

Named premises: none new (MdbSysZ's [P] `A64FrameMasks`). Case facts: MdbLive's `SysPlace` / `A64Layout`. New flat
invariants (definitions here): `DbgS`, `YieldS`, `SymL`.
-/
import Fl4ProofsA64.P1.MdbLiveU
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Sg Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS T Scs : Set U64}

/-! ## The symmetry facts -/

/-- **The debug lists are doubly linked** (module docstring). -/
structure DbgS (st : machine.Store S) [L : LawfulStore st] (T Cs : Set U64) (s : S) : Prop where
  dn : ∀ y ∈ T, L.mem s (dnA y) ≠ 0#u64 → L.mem s (dpA (L.mem s (dnA y))) = y
  dp : ∀ y ∈ T, L.mem s (dpA y) ≠ 0#u64 → L.mem s (dnA (L.mem s (dpA y))) = y
  hd : ∀ c ∈ Cs, L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS) ≠ 0#u64 →
    L.mem s (dpA (L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS))) = 0#u64 ∧
      L.mem s (affA (L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS))) = c
  aff : ∀ y ∈ T, L.mem s (dnA y) ≠ 0#u64 → L.mem s (affA (L.mem s (dnA y))) = L.mem s (affA y)

/-- **The yield links are symmetric** (module docstring). -/
structure YieldS (st : machine.Store S) [L : LawfulStore st] (T Scs : Set U64) (s : S) : Prop where
  fy : ∀ c ∈ Scs, L.mem s (scYieldFromA c) ≠ 0#u64 → L.mem s (yieldA (L.mem s (scYieldFromA c))) = c
  yf : ∀ t ∈ T, L.mem s (yieldA t) ≠ 0#u64 → L.mem s (scYieldFromA (L.mem s (yieldA t))) = t

/-- **The symmetry record beside `SysL`** (module docstring). -/
structure SymL (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (s : S) : Prop where
  dbg : DbgS st H.tcbs Cs s
  yld : YieldS st H.tcbs H.scs s

/-- No links at all (boot before the first `debug_append`, as `ValidReplies.empty`). -/
theorem SymL.empty {s : S} (hn : ∀ y ∈ H.tcbs, L.mem s (dnA y) = 0#u64 ∧ L.mem s (dpA y) = 0#u64 ∧
      L.mem s (yieldA y) = 0#u64)
    (hh : ∀ c ∈ Cs, L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS) = 0#u64)
    (hc : ∀ c ∈ H.scs, L.mem s (scYieldFromA c) = 0#u64) : SymL st H Cs s :=
  ⟨⟨fun y hy h => absurd (hn y hy).1 h, fun y hy h => absurd (hn y hy).2.1 h, fun c hc' h => absurd (hh c hc') h,
    fun y hy h => absurd (hn y hy).1 h⟩,
   ⟨fun c hc' h => absurd (hc c hc') h, fun y hy h => absurd (hn y hy).2.2 h⟩⟩

/-! ## Along agreeing words -/

section ag
variable {s s' : S}

/-- **`SymL` along `LiveAg` with the affinity words kept**, given the links' typing at the old state. -/
theorem SymL.ag (Y : SymL st H Cs s) (hz : DbgTz st H.tcbs Cs s) (hy : YT st H.tcbs H.scs s)
    (g : LiveAg st H Cs s s') (ha : ∀ t ∈ H.tcbs, L.mem s' (affA t) = L.mem s (affA t)) : SymL st H Cs s' := by
  obtain ⟨D, Yd⟩ := Y
  refine ⟨⟨fun y hy h0 => ?_, fun y hy h0 => ?_, fun c hc h0 => ?_, fun y hy h0 => ?_⟩,
    ⟨fun c hc h0 => ?_, fun t ht h0 => ?_⟩⟩
  · rw [(g.tcb y hy).2.2.2.2.1] at h0 ⊢
    rw [(g.tcb _ ((hz.dn y hy).ne0 h0)).2.2.2.2.2]; exact D.dn y hy h0
  · rw [(g.tcb y hy).2.2.2.2.2] at h0 ⊢
    rw [(g.tcb _ ((hz.dp y hy).ne0 h0)).2.2.2.2.1]; exact D.dp y hy h0
  · rw [g.dbg c hc] at h0 ⊢
    have hm := (hz.dh c hc).ne0 h0
    rw [(g.tcb _ hm).2.2.2.2.2, ha _ hm]; exact D.hd c hc h0
  · rw [(g.tcb y hy).2.2.2.2.1] at h0 ⊢
    rw [ha _ ((hz.dn y hy).ne0 h0), ha y hy]; exact D.aff y hy h0
  · rw [(g.sc c hc).2.2.2.1] at h0 ⊢
    rw [(g.tcb _ (hy.2.2 c hc h0)).2.2.1]; exact Yd.fy c hc h0
  · rw [(g.tcb t ht).2.2.1] at h0 ⊢
    rw [(g.sc _ (hy.2.1 t ht h0)).2.2.2.1]; exact Yd.yf t ht h0

end ag

/-- **The CNode decode's words miss the affinity words** (as MdbLiveC's `LiveAgN.uw` for the liveness words). -/
theorem aff_cnW {Ac : Set U64} {s0 s' : S}
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0)
    (hw : WritesIn st s0 s' (CnW st H.tcbs H.omega H.frame s0)) :
    ∀ t ∈ H.tcbs, L.mem s' (affA t) = L.mem s0 (affA t) := by
  obtain ⟨⟨Q, R, hQ⟩, -⟩ := hB
  have hT := hQ.tcbs
  have hcT : L.curW s0 ∈ H.tcbs := hQ.curT
  have hN := hQ.nodes _ hQ.cur
  intro y hy
  show L.mem s' (wa y 3520#u64) = L.mem s0 (wa y 3520#u64)
  refine hw.mem_eq (field_aligned (hT y hy) (by simp) (by simp)) fun hb => ?_
  rcases hb with (hl | ⟨hm, -⟩) | e | e
  · exact tlow_ne_field hT hy (by simp) (by simp) hl rfl
  · exact out_ne_field (hQ.omega _ hm) hy (hT y hy) (by simp) rfl
  · rw [stA_eq] at e
    exact field_ne (hT y hy) (hT _ hcT) (by simp) (by simp) (fun _ h' => by simp at h') e
  · exact node_ne_field hN (by rw [act_val]; omega) hy (hT y hy) (by simp) e.symm

/-! ## Clearing the incoming links -/

section clr
variable {s : S}

/-- **A TCB with null debug links heading no list is on no debug list.** -/
theorem DbgS.notIn (D : DbgS st H.tcbs Cs s) (h0 : H 0#u64 = none) {t : U64} (ht : t ∈ H.tcbs)
    (hn : L.mem s (dnA t) = 0#u64) (hp : L.mem s (dpA t) = 0#u64)
    (hh : ∀ c ∈ Cs, L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS) ≠ t) : ¬ DbgIn st H Cs s t := by
  have ht0 := ne0_of_heap h0 ht
  rintro (⟨y, hy, e | e⟩ | ⟨c, hc, e⟩)
  · have := D.dn y hy (by rw [e]; exact ht0)
    rw [e, hp] at this
    exact ne0_of_heap h0 hy this.symm
  · have := D.dp y hy (by rw [e]; exact ht0)
    rw [e, hn] at this
    exact ne0_of_heap h0 hy this.symm
  · exact hh c hc e

/-- **A TCB with `YIELD_TO` null is no SC's `YIELD_FROM`.** -/
theorem YieldS.notInT (Y : YieldS st H.tcbs H.scs s) (h0 : H 0#u64 = none) {t : U64} (ht : t ∈ H.tcbs)
    (hy : L.mem s (yieldA t) = 0#u64) : ¬ ∃ c ∈ H.scs, L.mem s (scYieldFromA c) = t := by
  rintro ⟨c, hc, e⟩
  have := Y.fy c hc (by rw [e]; exact ne0_of_heap h0 ht)
  rw [e, hy] at this
  obtain ⟨z, hz⟩ := hc
  exact ne0_of_heap h0 hz this.symm

/-- **An SC with `YIELD_FROM` null is no TCB's `YIELD_TO`.** -/
theorem YieldS.notInS (Y : YieldS st H.tcbs H.scs s) (h0 : H 0#u64 = none) {c : U64} (hc : c ∈ H.scs)
    (hy : L.mem s (scYieldFromA c) = 0#u64) : ¬ ∃ t ∈ H.tcbs, L.mem s (yieldA t) = c := by
  rintro ⟨t, ht, e⟩
  obtain ⟨z, hz⟩ := hc
  have := Y.yf t ht (by rw [e]; exact ne0_of_heap h0 hz)
  rw [e, hy] at this
  exact ne0_of_heap h0 ht this.symm

end clr

/-! ## `debug_remove` -/

section dr
variable {Cs : Set U64}

theorem rd_ne {s : S} {a b v : U64} (ha : Aligned a) (hb : Aligned b) (h : a ≠ b) : L.mem (L.wr s a v) b = L.mem s b :=
  by rw [L.mem_wr s a v b ha hb, if_neg h]

theorem rd_eq {s : S} {a v : U64} (ha : Aligned a) : L.mem (L.wr s a v) a = v := by
  rw [L.mem_wr s a v a ha ha, if_pos rfl]

/-- The four debug-list views (links, affinity, heads) of a state. -/
structure DView (st : machine.Store S) [L : LawfulStore st] (T Cs : Set U64) (s s' : S)
    (dn dp : U64 → U64) (hd : U64 → U64) : Prop where
  dn : ∀ y ∈ T, L.mem s' (dnA y) = dn y
  dp : ∀ y ∈ T, L.mem s' (dpA y) = dp y
  aff : ∀ y ∈ T, L.mem s' (affA y) = L.mem s (affA y)
  hd : ∀ c ∈ Cs, L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS) = hd c
  ksb : L.ksb s' = L.ksb s

/-- The view of a state itself. -/
theorem DView.refl (s : S) : DView st T Cs s s (fun y => L.mem s (dnA y)) (fun y => L.mem s (dpA y))
    (fun c => L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

section vw
variable {s s1 : S} {dn dp hd : U64 → U64} (hT : TcbPlaced T) (hN : ∀ c ∈ Cs, NodePlaced st T s c)
include hT hN

theorem DView.wdn (V : DView st T Cs s s1 dn dp hd) {x v : U64} (hx : x ∈ T) :
    DView st T Cs s (L.wr s1 (dnA x) v) (fun y => if y = x then v else dn y) dp hd := by
  have hx' := hT x hx
  have ha : Aligned (dnA x) := field_aligned hx' (by simp) (by simp)
  have hN1 : ∀ c ∈ Cs, NodePlaced st T s1 c := fun c hc => (hN c hc).ksb V.ksb
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun c hc => ?_, by rw [L.ksb_wr]; exact V.ksb⟩
  · by_cases e : y = x
    · subst e; rw [if_pos rfl]; exact rd_eq ha
    · rw [if_neg e, ← V.dn y hy]
      exact rd_ne ha (field_aligned (hT y hy) (by simp) (by simp))
        (field_ne hx' (hT y hy) (by simp) (by simp) fun h => absurd h.symm e)
  · rw [← V.dp y hy]
    exact rd_ne ha (field_aligned (hT y hy) (by simp) (by simp))
      (field_ne hx' (hT y hy) (by simp) (by simp) fun _ => by simp)
  · rw [← V.aff y hy]
    exact rd_ne ha (field_aligned (hT y hy) (by simp) (by simp))
      (field_ne hx' (hT y hy) (by simp) (by simp) fun _ => by simp)
  · rw [nodeAt_of_ksb (L.ksb_wr _ _ _), ← V.hd c hc]
    exact rd_ne ha (nodeAt_aligned (hN1 c hc) (by rw [debug_val]; omega) (by rw [debug_val]))
      fun e => node_ne_field (hN1 c hc) (by rw [debug_val]; omega) hx hx' (by simp) e.symm

theorem DView.wdp (V : DView st T Cs s s1 dn dp hd) {x v : U64} (hx : x ∈ T) :
    DView st T Cs s (L.wr s1 (dpA x) v) dn (fun y => if y = x then v else dp y) hd := by
  have hx' := hT x hx
  have ha : Aligned (dpA x) := field_aligned hx' (by simp) (by simp)
  have hN1 : ∀ c ∈ Cs, NodePlaced st T s1 c := fun c hc => (hN c hc).ksb V.ksb
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun c hc => ?_, by rw [L.ksb_wr]; exact V.ksb⟩
  · rw [← V.dn y hy]
    exact rd_ne ha (field_aligned (hT y hy) (by simp) (by simp))
      (field_ne hx' (hT y hy) (by simp) (by simp) fun _ => by simp)
  · by_cases e : y = x
    · subst e; rw [if_pos rfl]; exact rd_eq ha
    · rw [if_neg e, ← V.dp y hy]
      exact rd_ne ha (field_aligned (hT y hy) (by simp) (by simp))
        (field_ne hx' (hT y hy) (by simp) (by simp) fun h => absurd h.symm e)
  · rw [← V.aff y hy]
    exact rd_ne ha (field_aligned (hT y hy) (by simp) (by simp))
      (field_ne hx' (hT y hy) (by simp) (by simp) fun _ => by simp)
  · rw [nodeAt_of_ksb (L.ksb_wr _ _ _), ← V.hd c hc]
    exact rd_ne ha (nodeAt_aligned (hN1 c hc) (by rw [debug_val]; omega) (by rw [debug_val]))
      fun e => node_ne_field (hN1 c hc) (by rw [debug_val]; omega) hx hx' (by simp) e.symm

theorem DView.whd (V : DView st T Cs s s1 dn dp hd) {c0 v : U64} (hc0 : c0 ∈ Cs) :
    DView st T Cs s (L.wr s1 (L.nodeAt s1 c0 layout.node.DEBUG_TCBS) v) dn dp
      (fun c => if c = c0 then v else hd c) := by
  have hN1 : ∀ c ∈ Cs, NodePlaced st T s1 c := fun c hc => (hN c hc).ksb V.ksb
  have ho : layout.node.DEBUG_TCBS.val < 4288 := by rw [debug_val]; omega
  have ha : Aligned (L.nodeAt s1 c0 layout.node.DEBUG_TCBS) :=
    nodeAt_aligned (hN1 c0 hc0) ho (by rw [debug_val])
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun c hc => ?_, by rw [L.ksb_wr]; exact V.ksb⟩
  · rw [← V.dn y hy]
    exact rd_ne ha (field_aligned (hT y hy) (by simp) (by simp)) (node_ne_field (hN1 c0 hc0) ho hy (hT y hy) (by simp))
  · rw [← V.dp y hy]
    exact rd_ne ha (field_aligned (hT y hy) (by simp) (by simp)) (node_ne_field (hN1 c0 hc0) ho hy (hT y hy) (by simp))
  · rw [← V.aff y hy]
    exact rd_ne ha (field_aligned (hT y hy) (by simp) (by simp)) (node_ne_field (hN1 c0 hc0) ho hy (hT y hy) (by simp))
  · rw [nodeAt_of_ksb (L.ksb_wr _ _ _)]
    by_cases e : c = c0
    · subst e; rw [if_pos rfl]; exact rd_eq ha
    · rw [if_neg e, ← V.hd c hc]
      exact rd_ne ha (nodeAt_aligned (hN1 c hc) ho (by rw [debug_val]))
        fun e' => node_ne_node (hN1 c0 hc0) (hN1 c hc) ho ho (fun h => absurd h.symm e) (congrArg UScalar.val e')

end vw

/-- **`debug_remove`'s values** (`objects.rs:429–444`): the head of `t`'s core moves to `t`'s successor if `t` is
the head, otherwise the predecessor's `debug_next` does; the successor's `debug_prev` becomes the predecessor; `t`'s
links are cleared. -/
theorem objects.debug_remove.view (s : S) (t : U64) (hT : TcbPlaced T) (hN : ∀ c ∈ Cs, NodePlaced st T s c)
    (hD : DbgTz st T Cs s) (hc : L.mem s (affA t) ∈ Cs) (ht : t ∈ T) :
    objects.debug_remove st s t ⦃ s' => DView st T Cs s s'
      (fun y => if y = t then 0#u64 else
        if L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) ≠ t ∧ L.mem s (dpA t) ≠ 0#u64 ∧
          y = L.mem s (dpA t) then L.mem s (dnA t) else L.mem s (dnA y))
      (fun y => if y = t then 0#u64 else
        if L.mem s (dnA t) ≠ 0#u64 ∧ y = L.mem s (dnA t) then L.mem s (dpA t) else L.mem s (dpA y))
      (fun c => if c = L.mem s (affA t) ∧ L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) = t then
        L.mem s (dnA t) else L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS)) ⦄ := by
  unfold objects.debug_remove
  step with obj.Tcb.affinity.spec as ⟨cpu, ecpu⟩
  step with obj.node_get.spec as ⟨hd, ehd⟩
  step with obj.Tcb.debug_next.val as ⟨nx, enx⟩
  step with obj.Tcb.debug_prev.val as ⟨pv, epv⟩
  subst ecpu ehd enx epv
  have tnx := hD.dn t ht
  have tpv := hD.dp t ht
  have V0 := DView.refl (st := st) (T := T) (Cs := Cs) s
  refine WP.spec_bind (Pₘ := fun s1 => DView st T Cs s s1
      (fun y => if L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) ≠ t ∧ L.mem s (dpA t) ≠ 0#u64 ∧
          y = L.mem s (dpA t) then L.mem s (dnA t) else L.mem s (dnA y))
      (fun y => L.mem s (dpA y))
      (fun c => if c = L.mem s (affA t) ∧ L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) = t then
        L.mem s (dnA t) else L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS))) ?_ ?_
  · split
    · rename_i hh
      refine WP.spec_mono (obj.node_set.spec s _ _ _) fun s1 e => ?_
      subst e
      have V1 := V0.whd hT hN (v := L.mem s (dnA t)) hc
      refine ⟨fun y hy => ?_, V1.dp, V1.aff, fun c hc' => ?_, V1.ksb⟩
      · rw [V1.dn y hy, if_neg (fun h => h.1 hh)]
      · rw [V1.hd c hc']
        by_cases e : c = L.mem s (affA t)
        · rw [if_pos e, if_pos ⟨e, hh⟩]
        · rw [if_neg e, if_neg (fun h => e h.1)]
    · rename_i hh
      split
      · rename_i hp
        have hp0 : L.mem s (dpA t) ≠ 0#u64 := by simpa using hp
        have hpT : L.mem s (dpA t) ∈ T := tpv.ne0 hp0
        refine WP.spec_mono (obj.Tcb.set_debug_next.wr s _ _) fun s1 e => ?_
        subst e
        have V1 := V0.wdn hT hN (v := L.mem s (dnA t)) hpT
        refine ⟨fun y hy => ?_, V1.dp, V1.aff, fun c hc' => ?_, V1.ksb⟩
        · rw [V1.dn y hy]
          by_cases e : y = L.mem s (dpA t)
          · rw [if_pos e, if_pos ⟨hh, hp0, e⟩]
          · rw [if_neg e, if_neg (fun h => e h.2.2)]
        · rw [V1.hd c hc', if_neg (fun h => hh h.2)]
      · rename_i hp
        have hp0 : L.mem s (dpA t) = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using hp
        refine (WP.spec_ok _).2 ⟨fun y _ => ?_, V0.dp, V0.aff, fun c _ => ?_, V0.ksb⟩
        · rw [if_neg (fun h => h.2.1 hp0)]
        · rw [if_neg (fun h => hh h.2)]
  intro s1 V1
  refine WP.spec_bind (Pₘ := fun s2 => DView st T Cs s s2
      (fun y => if L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) ≠ t ∧ L.mem s (dpA t) ≠ 0#u64 ∧
          y = L.mem s (dpA t) then L.mem s (dnA t) else L.mem s (dnA y))
      (fun y => if L.mem s (dnA t) ≠ 0#u64 ∧ y = L.mem s (dnA t) then L.mem s (dpA t) else L.mem s (dpA y))
      (fun c => if c = L.mem s (affA t) ∧ L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) = t then
        L.mem s (dnA t) else L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS))) ?_ ?_
  · split
    · rename_i hn
      have hn0 : L.mem s (dnA t) ≠ 0#u64 := by simpa using hn
      have hnT : L.mem s (dnA t) ∈ T := tnx.ne0 hn0
      refine WP.spec_mono (obj.Tcb.set_debug_prev.wr s1 _ _) fun s2 e => ?_
      subst e
      have V2 := V1.wdp hT hN (v := L.mem s (dpA t)) hnT
      refine ⟨V2.dn, fun y hy => ?_, V2.aff, V2.hd, V2.ksb⟩
      rw [V2.dp y hy]
      by_cases e : y = L.mem s (dnA t)
      · rw [if_pos e, if_pos ⟨hn0, e⟩]
      · rw [if_neg e, if_neg (fun h => e h.2)]
    · rename_i hn
      have hn0 : L.mem s (dnA t) = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using hn
      refine (WP.spec_ok _).2 ⟨V1.dn, fun y hy => ?_, V1.aff, V1.hd, V1.ksb⟩
      rw [V1.dp y hy, if_neg (fun h => h.1 hn0)]
  intro s2 V2
  refine WP.spec_bind (obj.Tcb.set_debug_prev.wr s2 t 0#u64) fun s3 e3 => ?_
  subst e3
  have V3 := V2.wdp hT hN (v := 0#u64) ht
  refine WP.spec_mono (obj.Tcb.set_debug_next.wr _ t 0#u64) fun s4 e4 => ?_
  subst e4
  exact V3.wdn hT hN (v := 0#u64) ht

set_option maxHeartbeats 1000000 in
/-- **`debug_remove`'s values keep `DbgS` and take `t` off every list** (the case analysis of the module
docstring). -/
theorem DbgS.remove {s s' : S} {t : U64} (hT : TcbPlaced T) (D : DbgS st T Cs s) (hD : DbgTz st T Cs s)
    (hc : L.mem s (affA t) ∈ Cs) (ht : t ∈ T)
    (V : DView st T Cs s s'
      (fun y => if y = t then 0#u64 else
        if L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) ≠ t ∧ L.mem s (dpA t) ≠ 0#u64 ∧
          y = L.mem s (dpA t) then L.mem s (dnA t) else L.mem s (dnA y))
      (fun y => if y = t then 0#u64 else
        if L.mem s (dnA t) ≠ 0#u64 ∧ y = L.mem s (dnA t) then L.mem s (dpA t) else L.mem s (dpA y))
      (fun c => if c = L.mem s (affA t) ∧ L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) = t then
        L.mem s (dnA t) else L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS))) :
    DbgS st T Cs s' ∧ L.mem s' (dnA t) = 0#u64 ∧ L.mem s' (dpA t) = 0#u64 ∧
      ∀ c ∈ Cs, L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS) ≠ t := by
  have T0 : ∀ y ∈ T, y ≠ 0#u64 := fun y hy e => (hT y hy).ne0 (by rw [e]; rfl)
  have ht0 := T0 t ht
  -- abbreviations
  generalize hcpu : L.mem s (affA t) = cpu at hc V
  generalize hh : L.mem s (L.nodeAt s cpu layout.node.DEBUG_TCBS) = h at V
  generalize hn : L.mem s (dnA t) = n at V
  generalize hp : L.mem s (dpA t) = p at V
  -- facts at `s`
  have F1 : n ≠ 0#u64 → n ∈ T ∧ L.mem s (dpA n) = t ∧ L.mem s (affA n) = cpu := fun h0 => by
    subst hn hcpu; exact ⟨(hD.dn t ht).ne0 h0, D.dn t ht h0, D.aff t ht h0⟩
  have F2 : p ≠ 0#u64 → p ∈ T ∧ L.mem s (dnA p) = t := fun h0 => by
    subst hp; exact ⟨(hD.dp t ht).ne0 h0, D.dp t ht h0⟩
  have F3 : h = t → p = 0#u64 := fun e => by
    have := (D.hd cpu hc (by rw [hh, e]; exact ht0)).1
    rw [hh, e, hp] at this; exact this
  have F4 : n = t → p = t := fun e => by
    have := (F1 (by rw [e]; exact ht0)).2.1; rw [e, hp] at this; exact this
  have F6 : p = t → n = t := fun e => by
    have := (F2 (by rw [e]; exact ht0)).2; rw [e, hn] at this; exact this
  have Vdn := V.dn
  have Vdp := V.dp
  have Vhd := V.hd
  have Vaf := V.aff
  refine ⟨⟨fun y hy h0 => ?_, fun y hy h0 => ?_, fun c hc' h0 => ?_, fun y hy h0 => ?_⟩, ?_, ?_, fun c hc' => ?_⟩
  · -- `dn`
    rw [Vdn y hy] at h0 ⊢
    by_cases eyt : y = t
    · rw [if_pos eyt] at h0; exact absurd rfl h0
    rw [if_neg eyt] at h0 ⊢
    by_cases ec : h ≠ t ∧ p ≠ 0#u64 ∧ y = p
    · rw [if_pos ec] at h0 ⊢
      have hnt : n ≠ t := fun e => eyt (ec.2.2.trans (F4 e))
      obtain ⟨hnT, -, -⟩ := F1 h0
      rw [Vdp n hnT, if_neg hnt, if_pos ⟨h0, rfl⟩, ec.2.2]
    · rw [if_neg ec] at h0 ⊢
      have hzT := (hD.dn y hy).ne0 h0
      have hyz := D.dn y hy h0
      generalize hz : L.mem s (dnA y) = z at h0 hzT hyz
      have hzt : z ≠ t := fun e => by
        rw [e, hp] at hyz
        apply ec
        refine ⟨fun e' => ?_, by rw [hyz]; exact T0 y hy, hyz.symm⟩
        exact T0 y hy (by rw [← hyz]; exact F3 e')
      rw [Vdp z hzT, if_neg hzt]
      have hnz : ¬ (n ≠ 0#u64 ∧ z = n) := fun ⟨hn0, e⟩ => by
        have := (F1 hn0).2.1
        rw [← e, hyz] at this
        exact eyt this
      rw [if_neg hnz]; exact hyz
  · -- `dp`
    rw [Vdp y hy] at h0 ⊢
    by_cases eyt : y = t
    · rw [if_pos eyt] at h0; exact absurd rfl h0
    rw [if_neg eyt] at h0 ⊢
    by_cases ec : n ≠ 0#u64 ∧ y = n
    · rw [if_pos ec] at h0 ⊢
      have hpt : p ≠ t := fun e => eyt (ec.2.trans (F6 e))
      obtain ⟨hpT, -⟩ := F2 h0
      have hht : h ≠ t := fun e => h0 (F3 e)
      rw [Vdn p hpT, if_neg hpt, if_pos ⟨hht, h0, rfl⟩, ec.2]
    · rw [if_neg ec] at h0 ⊢
      have hzT := (hD.dp y hy).ne0 h0
      have hyz := D.dp y hy h0
      generalize hz : L.mem s (dpA y) = z at h0 hzT hyz
      have hzt : z ≠ t := fun e => by
        rw [e, hn] at hyz
        exact ec ⟨by rw [hyz]; exact T0 y hy, hyz.symm⟩
      rw [Vdn z hzT, if_neg hzt]
      have hpz : ¬ (h ≠ t ∧ p ≠ 0#u64 ∧ z = p) := fun hx => by
        obtain ⟨-, hp0, e⟩ := hx
        have := (F2 hp0).2
        rw [← e, hyz] at this
        exact eyt this
      rw [if_neg hpz]; exact hyz
  · -- `hd`
    rw [Vhd c hc'] at h0 ⊢
    by_cases ec : c = cpu ∧ h = t
    · rw [if_pos ec] at h0 ⊢
      obtain ⟨hnT, -, hna⟩ := F1 h0
      have hnt : n ≠ t := fun e => by
        have := F4 e; rw [F3 ec.2] at this; exact ht0 this.symm
      rw [Vdp n hnT, if_neg hnt, if_pos ⟨h0, rfl⟩, F3 ec.2, Vaf n hnT, hna, ec.1]
      exact ⟨rfl, rfl⟩
    · rw [if_neg ec] at h0 ⊢
      have hzT := (hD.dh c hc').ne0 h0
      obtain ⟨hz0, hza⟩ := D.hd c hc' h0
      generalize hz : L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS) = z at h0 hzT hz0 hza
      have hzt : z ≠ t := fun e => by
        rw [e, hcpu] at hza
        subst hza
        rw [hz, e] at hh
        exact ec ⟨rfl, hh.symm⟩
      rw [Vdp z hzT, if_neg hzt, Vaf z hzT]
      have hnz : ¬ (n ≠ 0#u64 ∧ z = n) := fun ⟨hn0, e⟩ => by
        have := (F1 hn0).2.1
        rw [← e, hz0] at this
        exact ht0 this.symm
      rw [if_neg hnz]; exact ⟨hz0, hza⟩
  · -- `aff`
    rw [Vdn y hy] at h0 ⊢
    by_cases eyt : y = t
    · rw [if_pos eyt] at h0; exact absurd rfl h0
    rw [if_neg eyt] at h0 ⊢
    by_cases ec : h ≠ t ∧ p ≠ 0#u64 ∧ y = p
    · rw [if_pos ec] at h0 ⊢
      obtain ⟨hnT, -, hna⟩ := F1 h0
      obtain ⟨hpT, hpd⟩ := F2 ec.2.1
      rw [Vaf n hnT, Vaf y hy, hna, ec.2.2]
      have := D.aff p hpT (by rw [hpd]; exact ht0)
      rw [hpd, hcpu] at this; exact this
    · rw [if_neg ec] at h0 ⊢
      have hzT := (hD.dn y hy).ne0 h0
      rw [Vaf _ hzT, Vaf y hy]; exact D.aff y hy h0
  · rw [Vdn t ht, if_pos rfl]
  · rw [Vdp t ht, if_pos rfl]
  · rw [Vhd c hc']
    by_cases ec : c = cpu ∧ h = t
    · rw [if_pos ec]
      intro e
      have := F4 e; rw [F3 ec.2] at this; exact ht0 this.symm
    · rw [if_neg ec]
      intro e
      have h0 : L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS) ≠ 0#u64 := by rw [e]; exact ht0
      have hza := (D.hd c hc' h0).2
      rw [e, hcpu] at hza
      subst hza
      rw [e] at hh
      exact ec ⟨rfl, hh.symm⟩

/-- **`debug_remove t` keeps `DbgS` and takes `t` off every debug list** (module docstring). -/
theorem objects.debug_remove.sym (s : S) (t : U64) (hT : TcbPlaced T) (hN : ∀ c ∈ Cs, NodePlaced st T s c)
    (hD : DbgTz st T Cs s) (D : DbgS st T Cs s) (hc : L.mem s (affA t) ∈ Cs) (ht : t ∈ T) :
    objects.debug_remove st s t ⦃ s' => DbgS st T Cs s' ∧ L.mem s' (dnA t) = 0#u64 ∧ L.mem s' (dpA t) = 0#u64 ∧
      (∀ c ∈ Cs, L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS) ≠ t) ∧
      (∀ y ∈ T, L.mem s' (affA y) = L.mem s (affA y)) ⦄ :=
  WP.spec_mono (objects.debug_remove.view s t hT hN hD hc ht) fun _ V =>
    by
    obtain ⟨a1, a2, a3, a4⟩ := DbgS.remove hT D hD hc ht V
    exact ⟨a1, a2, a3, a4, V.aff⟩

end dr

/-! ## `cancel_yield_to` -/

section cy
variable {Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

set_option maxHeartbeats 1000000 in
/-- **`cancel_yield_to t` keeps `YieldS`** and clears `t`'s `YIELD_TO` and its SC's `YIELD_FROM`; every other yield
link is kept (module docstring). -/
theorem schedcontext.cancel_yield_to.sym (s : S) (t : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (ht : t ∈ T) (Y : YieldS st T Scs s) :
    schedcontext.cancel_yield_to st s t ⦃ s' => YieldS st T Scs s' ∧ L.mem s' (yieldA t) = 0#u64 ∧
      (∀ c ∈ Scs, L.mem s (yieldA t) ≠ 0#u64 → c = L.mem s (yieldA t) → L.mem s' (scYieldFromA c) = 0#u64) ∧
      (∀ y ∈ T, y ≠ t → L.mem s' (yieldA y) = L.mem s (yieldA y)) ∧
      (∀ c ∈ Scs, c ≠ L.mem s (yieldA t) → L.mem s' (scYieldFromA c) = L.mem s (scYieldFromA c)) ⦄ := by
  have hT := h.1.choose_spec.choose_spec.tcbs
  have h0 := h.1.choose_spec.choose_spec
  have hO := h.2.2.1.1
  have hyt := h.2.2.1.2.2.yt
  have ht' := hT t ht
  have T0 : t ≠ 0#u64 := fun e => ht'.ne0 (by rw [e]; rfl)
  have aY : ∀ y ∈ T, Aligned (yieldA y) := fun y hy => field_aligned (hT y hy) (by simp) (by simp)
  have aF : ∀ c ∈ Scs, Aligned (scYieldFromA c) := fun c hc =>
    (h0.omega _ (h.2.2.2.2.sub _ (hO.syW c hc))).1
  -- an SC's `YIELD_FROM` word is no TCB field
  have fy : ∀ c ∈ Scs, ∀ y ∈ T, scYieldFromA c ≠ yieldA y := fun c hc y hy e =>
    out_ne_field (h0.omega _ (h.2.2.2.2.sub _ (hO.syW c hc))) hy (hT y hy) (K := 3472#u64) (by simp)
      (congrArg UScalar.val e.symm)
  -- distinct SCs' `YIELD_FROM` words differ
  have ff : ∀ c ∈ Scs, ∀ c' ∈ Scs, c ≠ c' → scYieldFromA c ≠ scYieldFromA c' := fun c hc c' hc' hne e => by
    have h1 := (sc_facts hO hc).2.2.2.2.2.2.2
    have h2 := (sc_facts hO hc').2.2.2.2.2.2.2
    have := (sc_facts hO hc).1; have := (sc_facts hO hc').1
    have hv := congrArg UScalar.val e
    unfold scYieldFromA at hv; rw [h1, h2] at hv
    rcases hO.scDisj c hc c' hc' hne with g | g <;> omega
  unfold schedcontext.cancel_yield_to
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  split
  · rename_i hb; exact absurd (by simpa [eb] using hb) T0
  step with obj.Tcb.yield_to.spec as ⟨i, ei⟩
  split
  · rename_i hi
    have hi0 : i ≠ 0#u64 := by simpa using hi
    have hiS : i ∈ Scs := by rw [ei]; exact hyt.2.1 t ht (by rw [← ei]; exact hi0)
    have hfi : L.mem s (scYieldFromA i) = t := by rw [ei]; exact Y.yf t ht (by rw [← ei]; exact hi0)
    step with obj.Sc.set_yield_from.spec as ⟨s1, e1⟩
    subst e1
    step with obj.Tcb.set_yield_to.spec as ⟨s2, e2⟩
    subst e2
    rw [← ei]
    -- the new values
    have vY : ∀ y ∈ T, L.mem (L.wr (L.wr s (scYieldFromA i) 0#u64) (yieldA t) 0#u64) (yieldA y) =
        if y = t then 0#u64 else L.mem s (yieldA y) := fun y hy => by
      by_cases e : y = t
      · subst e; rw [if_pos rfl]; exact rd_eq (aY y hy)
      · rw [if_neg e, rd_ne (aY t ht) (aY y hy) (field_ne ht' (hT y hy) (by simp) (by simp)
          fun h' => absurd h'.symm e), rd_ne (aF i hiS) (aY y hy) (fy i hiS y hy)]
    have vF : ∀ c ∈ Scs, L.mem (L.wr (L.wr s (scYieldFromA i) 0#u64) (yieldA t) 0#u64) (scYieldFromA c) =
        if c = i then 0#u64 else L.mem s (scYieldFromA c) := fun c hc => by
      rw [rd_ne (aY t ht) (aF c hc) (fun e => fy c hc t ht e.symm)]
      by_cases e : c = i
      · subst e; rw [if_pos rfl]; exact rd_eq (aF c hc)
      · rw [if_neg e]; exact rd_ne (aF i hiS) (aF c hc) (ff i hiS c hc (fun h' => e h'.symm))
    refine ⟨⟨fun c hc h0' => ?_, fun y hy h0' => ?_⟩, by rw [vY t ht, if_pos rfl],
      fun c hc _ e => by rw [vF c hc, if_pos e], fun y hy hne => by rw [vY y hy, if_neg hne],
      fun c hc hne => by rw [vF c hc, if_neg hne]⟩
    · rw [vF c hc] at h0' ⊢
      by_cases e : c = i
      · rw [if_pos e] at h0'; exact absurd rfl h0'
      rw [if_neg e] at h0' ⊢
      have hzT := hyt.2.2 c hc h0'
      have hzt : L.mem s (scYieldFromA c) ≠ t := fun e' => by
        have := Y.fy c hc h0'
        rw [e', ← ei] at this; exact e this.symm
      rw [vY _ hzT, if_neg hzt]; exact Y.fy c hc h0'
    · rw [vY y hy] at h0' ⊢
      by_cases e : y = t
      · rw [if_pos e] at h0'; exact absurd rfl h0'
      rw [if_neg e] at h0' ⊢
      have hzS := hyt.2.1 y hy h0'
      have hzi : L.mem s (yieldA y) ≠ i := fun e' => by
        have := Y.yf y hy h0'
        rw [e', hfi] at this; exact e this.symm
      rw [vF _ hzS, if_neg hzi]; exact Y.yf y hy h0'
  · rename_i hi
    have hi0 : i = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using hi
    refine (WP.spec_ok _).2 ⟨Y, by rw [← ei]; exact hi0, fun c hc hne _ => absurd (by rw [← ei]; exact hi0) hne,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end cy

/-! ## The syscall tops -/

section top
variable {A : Type _} {ar : machine.Arch A}

/-- **The untyped arm of `decode_invocation` keeps `SysL`** (MdbLiveU's `untyped.decode.sysL`; the untyped arm has
no `first_phase` check, `syscall.rs:138`). -/
theorem syscall.decode_invocation.untyped_sysL (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact untyped.decode.sysL hA D P B hcap hfm a lbl len buf

/-- **CNode Copy / Mint / Move / Mutate / Rotate at `decode_invocation` keep `SysL ∧ SymL`** (MdbLiveC's
`cnode_sysL` with `SymL.ag` over `LiveAg.cnW` / `aff_cnW`). -/
theorem syscall.decode_invocation.cnode_symL {U Ac : Set U64} {ia ie : Nat} {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : obj.Slot}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (a : A) {lbl : U64} (len : U64) (blk call don fp : Bool) (buf : U64)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hcap : obj.Slot.cap st slot s = ok cap) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hc : RootOK OS cap := RootOK.of_slot P.ty P.src hcap
  refine WP.spec_mono (WP.spec_and (syscall.decode_invocation.cnode_sysL D P B a len blk call don fp buf hl hf hcap)
    (syscall.decode_invocation.cnodeG (P := fun s' => WritesIn st s s' (CnW st H.tcbs H.omega H.frame s))
      (WritesIn.refl _ _) a len slot cap blk call don fp buf extra hf
      (WP.spec_mono (cnode.decode.cnode_cn P.os P.win q P.ty B.sys.stz.1.1 a hl cap hc P.ext)
        fun _ h => h.2))) ?_
  rintro ⟨_, _, _⟩ ⟨h1, hw⟩
  exact ⟨h1, Y.ag (XInv.dbg D.bxi.2.2.1) D.bxi.2.2.1.2.2.yt
    (LiveAg.cnW D.bxi (runnable_ne_inactive D.run) hw) (aff_cnW D.bxi hw)⟩

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
