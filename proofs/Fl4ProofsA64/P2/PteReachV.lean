/-
# P2 (AArch64, line P2-A64I gen 6): the reachability convention at a state with the VSpace layout (`VsLayA` [J])

AArch64 only (hand-written), the counterpart of x86_64's `P2/PteReach.lean` section 3 (line pte gen 8) without P3:
x86_64 reads the VSpace layout off its P3 bundle (`SlJAtZ`: `TopPlaced`, `VsRel`, `PoolsIn`); here the P2 stand-in
**`VsLayA K Pp Tb Lv σ`** [J] is the 4-level page-table and ASID-pool layout at a state `σ`:

* `ty`: P1's VSpace typing `VsTy K.ksb Pp Tb Lv σ` (`P1/QueueVsTy.lean`): every nonzero ASID-table entry is a pool of
  `Pp`; a nonzero pool entry tagged `ROOT_S1` (and the untagged value of one tagged `ROOT_HIGH`) is a level-0 table
  of `Tb`; a valid table descriptor in a table of level `k < 3` names a table of level `k + 1`. The levels
  `L0 … L3` of the ruling are `{p ∈ Tb | Lv p = k}` (disjoint as sets since `Lv` is a function);
* `ksb`, `ksf`: `σ`'s kernel base is the layout's, aligned, and its ASID table (`ks + 772352`, 128 words) does not
  wrap; `lv`, `al`, `pt`: levels are at most 3, pools and tables are aligned 4 KiB pages that do not wrap, no pool
  is a table (so the words of distinct objects differ);
* `tab`, `gate`: the ASID-table words and the pools' and tables' words are region `.none`, no user words, in no
  VCPU; `ks`, `asw`: no table word is a kernel-state word or an ASID-table word.

PageMap and Delete-with-PTE share this `VsLayA`. With `GateAg K m σ` (`σ` agrees with `m` on the convention's gate
words, as x86_64):

* `asid_table_mem`, `unmap_root_congr`, `body_congr`, `loop_congr_inv`, `loop_ok_inv`, `lpsl_body_spec`: the walk
  at the memory store, congruences, and the loop step over P1's invariant `LkI`;
* `named_tb`, `reach_lkI`: a root named in `m` is a level-0 table, named alike at `σ`; every loop state the walk
  reaches in `m` is a `LkI` state;
* **`walk_agree`**: `lookup_pt_slot` from a root named in `m` answers alike at `σ` and in `m`;
* **`ptesR_sub`**: every convention word is a leaf entry (a word of a level-3 table of `Tb`);
* **`leaf_not_walkW`**: a leaf entry is no word a walk in `m` reads before the leaf;
* **`ptesR_of_run`**: the entry a run finds at `σ` (`unmap_root` named the root, `lookup_pt_slot` reached shift
  `PAGE_BITS`) is a convention word.

Named premise: [J] `VsLayA` (an argument; the VSpace layout facts of the P3 bundle on x86_64). No existing statement
changed.

Gen 11 (Architect 05:06Z note 1): **`GateAgT`** (the walk-word agreement: pools' / tables' words off the
convention and the ASID-table words), `GateAgT.of`, and a `…T` form of every walk lemma over it (`gate_poolT`,
`named_tbT`, `gate_slotT`, `reach_lkIT`, `reach_stepT`, `walk_agreeT`, `walk_leafT`, `ptesR_subT`,
`leaf_not_walkWT`, `ptesR_of_runT`); the `GateAg` statements are unchanged, now instances.
-/
import Fl4ProofsA64.P2.PteReach
import Fl4ProofsA64.P1.QueueVsTy
import Fl4ProofsA64.P2.InvVsW
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.OwnMapV Fl4ProofsA64.P2.OwnMapP
open Fl4ProofsA64.P2.PathObl (bind_guard_congr post_of_ok)

local notation "wa" => core.num.U64.wrapping_add

/-! ## The walk at the memory store -/

/-- The ASID-table word `asid_table` reads for `high = i`. -/
def atW (k i : U64) : U64 := wa k (wa 772352#u64 (core.num.U64.wrapping_mul (i &&& 127#u64) 8#u64))

theorem asid_table_spec (m : U64 → U64) (k i : U64) :
    vspace.asid_table memSt (m, k) i ⦃ v => v = m (atW k i) ⦄ := by
  unfold vspace.asid_table obj.ks_get
  rw [eq_of_spec_fd P0.Consts.vspace.N_ASID_POOLS.spec, eq_of_spec_fd P0.Consts.layout.ks.ASID_TABLE.spec]
  simp only [bind_ok]
  step as ⟨i1, hi1⟩
  try (have e1 : i1 = 127#u64 := UScalar.eq_of_val_eq (by scalar_tac)
       subst e1)
  simp only [lift, bind_ok, memSt_ks, memSt_read]
  exact (WP.spec_ok _).2 rfl

theorem asid_table_mem (m : U64 → U64) (k i : U64) : vspace.asid_table memSt (m, k) i = ok (m (atW k i)) :=
  eq_of_spec_fd (asid_table_spec m k i)

theorem atW_val {k : U64} (hk : k.val + 773376 ≤ 2 ^ 64) (i : U64) :
    (atW k i).val = k.val + 772352 + 8 * (i &&& 127#u64).val := by
  have h1 := and127 i
  have h2 : (i.val &&& 127) ≤ 127 := Nat.and_le_right
  unfold atW
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits] <;> omega

/-- `unmap_root` answers alike in two memories agreeing on the ASID-table words and on the pool entry it reads. -/
theorem unmap_root_congr {m1 m2 : U64 → U64} {k asid : U64} (h1 : ∀ i, m1 (atW k i) = m2 (atW k i))
    (h2 : ∀ i1, asid >>> vspace.ASID_LOW_BITS = ok i1 → m2 (atW k i1) ≠ 0#u64 →
      m1 (wa (m2 (atW k i1)) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) =
        m2 (wa (m2 (atW k i1)) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64))) :
    vspace.unmap_root memSt (m1, k) asid = vspace.unmap_root memSt (m2, k) asid := by
  unfold vspace.unmap_root
  refine bind_guard_congr ?_ (fun _ _ => rfl)
  unfold vspace.find_asid_raw
  refine bind_guard_congr rfl fun i _ => ?_
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  refine bind_guard_congr rfl fun i1 hi1 => ?_
  rw [asid_table_mem, asid_table_mem, h1 i1]
  simp only [bind_ok]
  refine ite_congr rfl (fun _ => rfl) (fun hne => ?_)
  simp only [lift, bind_ok, memSt_read]
  rw [h2 i1 hi1 hne]

/-- The loop body answers alike in two memories agreeing on the slot it reads (at a level `> 0`). -/
theorem body_congr {m1 m2 : U64 → U64} {k va sh sl lv : U64} (h : lv > 0#u64 → m1 sl = m2 sl) :
    vspace.lookup_pt_slot_loop.body memSt (m1, k) va sh sl lv =
      vspace.lookup_pt_slot_loop.body memSt (m2, k) va sh sl lv := by
  unfold vspace.lookup_pt_slot_loop.body
  by_cases hl : lv > 0#u64
  · rw [if_pos hl, if_pos hl, memSt_read, memSt_read, h hl]
  · rw [if_neg hl, if_neg hl]

/-- **Loops agree on an invariant** that the second one keeps, decreasing `μ`. -/
theorem loop_congr_inv {α β : Type} {f g : α → Result (ControlFlow α β)} (μ : α → Nat) (I : α → Prop)
    (hfg : ∀ x, I x → f x = g x) (hI : ∀ x y, I x → g x = ok (ControlFlow.cont y) → I y ∧ μ y < μ x) :
    ∀ x, I x → loop f x = loop g x := by
  intro x
  induction hn : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hx
    rw [loop, loop, hfg x hx]
    refine bind_guard_congr rfl fun c hc => ?_
    cases c with
    | cont y => exact ih (μ y) (hn ▸ (hI x y hx hc).2) y rfl (hI x y hx hc).1
    | done z => rfl

/-- **A loop's answer from an invariant state** satisfies what every `done` step from an invariant state gives. -/
theorem loop_ok_inv {α β : Type} {g : α → Result (ControlFlow α β)} (μ : α → Nat) (I : α → Prop) (Q : β → Prop)
    (hI : ∀ x y, I x → g x = ok (ControlFlow.cont y) → I y ∧ μ y < μ x)
    (hQ : ∀ x z, I x → g x = ok (ControlFlow.done z) → Q z) :
    ∀ x, I x → ∀ z, loop g x = ok z → Q z := by
  intro x
  induction hn : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hx z h
    rw [loop] at h
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    cases c with
    | cont y => exact ih (μ y) (hn ▸ (hI x y hx hc).2) y rfl (hI x y hx hc).1 z h
    | done z' =>
      have e : z' = z := ok_inj_ff h
      subst e
      exact hQ x z' hx hc

section lay
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxHeartbeats 2000000 in
/-- **One loop step at a `VsTy` memory** keeps P1's `LkI` and lowers the level; a `done` step answers the state's
shift and slot. -/
theorem lpsl_body_spec {kb : U64} {Pp Tb : Set U64} {Lv : U64 → Nat} {σ : S} (h : VsTy st kb Pp Tb Lv σ)
    {k va : U64} {x : U64 × U64 × U64} (hx : LkI Tb Lv x) :
    vspace.lookup_pt_slot_loop.body memSt (L.mem σ, k) va x.1 x.2.1 x.2.2 ⦃ c =>
      (∀ y, c = ControlFlow.cont y → LkI Tb Lv y ∧ y.2.2.val < x.2.2.val) ∧
        (∀ z, c = ControlFlow.done z → z = (x.1, x.2.1)) ⦄ := by
  obtain ⟨sh, sl, lv⟩ := x
  obtain ⟨hl3, hsh, p, hp, hlv, o, ho, h8, e⟩ := hx
  simp only at hl3 hsh hlv e
  subst e
  dsimp only
  unfold vspace.lookup_pt_slot_loop.body
  split
  · rename_i hpos
    have hpos' : 0 < lv.val := by simpa using hpos
    rw [memSt_read, bind_ok]
    refine WP.spec_bind (vspace.is_table.tag _ sh) fun b hb => ?_
    split
    · rename_i hbt
      obtain ⟨hT, hL⟩ := h.desc p hp (by omega) o ho h8 (hb hbt)
      step as ⟨lv1, hlv1⟩
      simp only [lift, bind_ok, vspace.table_of, layout.pptr]
      refine WP.spec_bind (vspace.entry_addr.off _ va _) fun sl1 ⟨o1, ho1, h81, e1⟩ => ?_
      refine (WP.spec_ok _).2 ⟨fun y hy => ?_, fun z hz => by cases hz⟩
      cases hy
      refine ⟨⟨?_, ?_, _, hT, ?_, o1, ho1, h81, e1⟩, ?_⟩
      · simp only; omega
      · simp only
        have h9 : (core.num.U64.wrapping_sub sh 9#u64).val = sh.val - 9 := by
          simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
        rw [h9]; omega
      · simp only; rw [hL]; omega
      · show lv1.val < lv.val
        omega
    · refine (WP.spec_ok _).2 ⟨fun y hy => ?_, fun z hz => ?_⟩
      · cases hy
      · cases hz; rfl
  · refine (WP.spec_ok _).2 ⟨fun y hy => ?_, fun z hz => ?_⟩
    · cases hy
    · cases hz; rfl

variable (st) in
/-- **The VSpace layout at `σ`** [J] (module docstring). -/
structure VsLayA (K : KLayoutP) (Pp Tb : Set U64) (Lv : U64 → Nat) (σ : S) : Prop where
  ty : VsTy st K.ksb Pp Tb Lv σ
  ksb : L.ksb σ = K.ksb
  ksf : K.ksb.val % 8 = 0 ∧ K.ksb.val + 773376 ≤ 2 ^ 64
  lv : ∀ p ∈ Tb, Lv p ≤ 3
  al : ∀ p, p ∈ Pp ∨ p ∈ Tb → p.val % 4096 = 0 ∧ p.val + 4096 ≤ 2 ^ 64
  pt : ∀ p ∈ Pp, p ∉ Tb
  tab : ∀ b : U64, (∃ j : U64, j.val < 128 ∧ b.val = K.ksb.val + 772352 + 8 * j.val) →
    OwnMap.region K.toKLayout b = .none ∧ b ∉ K.user
  gate : ∀ b, PtW (Pp ∪ Tb) b →
    OwnMap.region K.toKLayout b = .none ∧ b ∉ K.user ∧ ¬ ∃ v, InVcpu K.toKLayoutV v b
  ks : ∀ b, PtW Tb b → ∀ o : U64, o.val < 223488 → b ≠ wa K.ksb o
  asw : ∀ b, PtW (Pp ∪ Tb) b → ¬ ∃ j : U64, j.val < 128 ∧ b.val = K.ksb.val + 772352 + 8 * j.val

variable (st) in
/-- `σ` agrees with `m` on the gate words of the convention (x86_64's `GateAg`). -/
def GateAg (K : KLayoutP) (m : U64 → U64) (σ : S) : Prop :=
  ∀ w, OwnMap.region K.toKLayout w = .none → w ∉ ptesR K m → w ∉ K.user → Aligned w → L.mem σ w = m w

variable {K : KLayoutP} {Pp Tb : Set U64} {Lv : U64 → Nat} {σ : S} {m : U64 → U64}

theorem ptw_val (hV : VsLayA st K Pp Tb Lv σ) {p o : U64} (hp : p ∈ Pp ∨ p ∈ Tb) (ho : o.val < 4096) :
    (wa p o).val = p.val + o.val := by
  have := (hV.al p hp).2
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega

/-- Words of distinct pages differ. -/
theorem page_ne (hV : VsLayA st K Pp Tb Lv σ) {p q o o' : U64} (hp : p ∈ Pp ∨ p ∈ Tb) (hq : q ∈ Pp ∨ q ∈ Tb)
    (hne : p ≠ q) (ho : o.val < 4096) (ho' : o'.val < 4096) : wa p o ≠ wa q o' := by
  intro e
  have e1 := congrArg UScalar.val e
  have a1 := hV.al p hp
  have a2 := hV.al q hq
  rw [ptw_val hV hp ho, ptw_val hV hq ho'] at e1
  exact hne (UScalar.eq_of_val_eq (by omega))

/-- A pool or table word is a gate word of `σ` when it is no convention word. -/
theorem gate_ptw (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAg st K m σ) {b : U64} (hb : PtW (Pp ∪ Tb) b)
    (hn : b ∉ ptesR K m) : L.mem σ b = m b := by
  obtain ⟨hr, hu, -⟩ := hV.gate b hb
  obtain ⟨p, hp, o, ho, h8, rfl⟩ := hb
  have a := (hV.al p hp).1
  refine hag _ hr hn hu ?_
  unfold Aligned
  rw [ptw_val hV hp ho]
  omega

/-- The ASID-table words agree. -/
theorem gate_atW (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAg st K m σ) (i : U64) :
    L.mem σ (atW K.ksb i) = m (atW K.ksb i) := by
  have hv := atW_val hV.ksf.2 i
  have h1 := and127 i
  have hw : ∃ j : U64, j.val < 128 ∧ (atW K.ksb i).val = K.ksb.val + 772352 + 8 * j.val :=
    ⟨i &&& 127#u64, by omega, hv⟩
  obtain ⟨hr, hu⟩ := hV.tab _ hw
  refine hag _ hr (fun h => h.2.1 (Or.inl hw)) hu ?_
  unfold Aligned
  rw [hv]
  have := hV.ksf.1
  omega

variable (st) in
/-- (gen 11) **The walk-word agreement**: `σ` agrees with `m` on the pools' and tables' words off the convention and
on the ASID-table words — the two facts every walk lemma below reads off `GateAg` (`gate_ptw`, `gate_atW`). Unlike
`GateAg` it says nothing of other region-`.none` words (a VCPU's, which a VCPU-enabled epoch does not fix). -/
structure GateAgT (K : KLayoutP) (Pp Tb : Set U64) (m : U64 → U64) (σ : S) : Prop where
  ptw : ∀ b, PtW (Pp ∪ Tb) b → b ∉ ptesR K m → L.mem σ b = m b
  atw : ∀ i, L.mem σ (atW K.ksb i) = m (atW K.ksb i)

/-- `GateAg` gives the walk-word agreement. -/
theorem GateAgT.of (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAg st K m σ) : GateAgT st K Pp Tb m σ :=
  ⟨fun _ hb hn => gate_ptw hV hag hb hn, gate_atW hV hag⟩

/-- (gen 11) `gate_pool` over the walk-word agreement `GateAgT`. -/
theorem gate_poolT (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAgT st K Pp Tb m σ) {asid i1 : U64}
    (hi1 : asid >>> vspace.ASID_LOW_BITS = ok i1) (hne : m (atW K.ksb i1) ≠ 0#u64) :
    m (atW K.ksb i1) ∈ Pp ∧
    L.mem σ (wa (m (atW K.ksb i1)) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) =
      m (wa (m (atW K.ksb i1)) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) := by
  have et := hag.atw i1
  have h1 := and127 i1
  have h2 : (i1.val &&& 127) ≤ 127 := Nat.and_le_right
  have hP : m (atW K.ksb i1) ∈ Pp := by
    rw [← et]
    refine hV.ty.tbl _ ?_ ?_ ?_ (fun h0 => hne (by rw [← et]; exact h0)) <;>
      simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits] <;> omega
  refine ⟨hP, hag.ptw _ ⟨_, Or.inl hP, _, ?_, ?_, rfl⟩ fun h => h.2.1 (Or.inr (Or.inl
    ⟨asid, i1, _, hi1, asid_table_mem m K.ksb i1, hne, rfl⟩))⟩
  · rw [mul8_val (and511 asid)]; have := and511 asid; omega
  · rw [mul8_val (and511 asid)]; omega

/-- The pool entry `find_asid_raw` reads from a nonzero ASID-table entry in `m` agrees, its pool a pool of `Pp`. -/
theorem gate_pool (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAg st K m σ) {asid i1 : U64}
    (hi1 : asid >>> vspace.ASID_LOW_BITS = ok i1) (hne : m (atW K.ksb i1) ≠ 0#u64) :
    m (atW K.ksb i1) ∈ Pp ∧
    L.mem σ (wa (m (atW K.ksb i1)) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) =
      m (wa (m (atW K.ksb i1)) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) :=
  gate_poolT hV (GateAgT.of hV hag) hi1 hne

/-- (gen 11) `named_tb` over the walk-word agreement `GateAgT`. -/
theorem named_tbT (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAgT st K Pp Tb m σ) {asid r : U64} {hi : Bool} :
    vspace.unmap_root st σ asid = vspace.unmap_root memSt (m, K.ksb) asid ∧
    (vspace.unmap_root memSt (m, K.ksb) asid = ok (some (r, hi)) → r ∈ Tb ∧ Lv r = 0) := by
  have e : vspace.unmap_root st σ asid = vspace.unmap_root memSt (m, K.ksb) asid := by
    rw [unmap_root_mem, hV.ksb]
    exact unmap_root_congr (hag.atw) fun i1 hi1 hne => (gate_poolT hV hag hi1 hne).2
  refine ⟨e, fun hr => ?_⟩
  have hs := vspace.unmap_root.ty hV.ty hV.ksb asid
  rw [e, hr] at hs
  exact (WP.spec_ok _).1 hs r hi rfl

/-- **A root named in `m` is a level-0 table of `Tb`**, named alike at `σ`. -/
theorem named_tb (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAg st K m σ) {asid r : U64} {hi : Bool} :
    vspace.unmap_root st σ asid = vspace.unmap_root memSt (m, K.ksb) asid ∧
    (vspace.unmap_root memSt (m, K.ksb) asid = ok (some (r, hi)) → r ∈ Tb ∧ Lv r = 0) :=
  named_tbT hV (GateAgT.of hV hag)

/-- The loop's first state from a root. -/
theorem lkI_root (hV : VsLayA st K Pp Tb Lv σ) {r va sl : U64} (hr : r ∈ Tb) (h0 : Lv r = 0)
    (hsl : vspace.entry_addr r va vspace.TOP_LEVEL_SHIFT = ok sl) : LkI Tb Lv (vspace.TOP_LEVEL_SHIFT, sl, 3#u64) := by
  obtain ⟨o, ho, h8, e⟩ := post_of_ok (vspace.entry_addr.off r va vspace.TOP_LEVEL_SHIFT) hsl
  unfold LkI; exact ⟨by simp, by simp [vspace.TOP_LEVEL_SHIFT], r, hr, by simp [h0], o, ho, h8, e⟩

/-- (gen 11) `gate_slot` over the walk-word agreement `GateAgT`. -/
theorem gate_slotT (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAgT st K Pp Tb m σ) {r va : U64} (hr : NamedM m K.ksb r)
    {x : U64 × U64 × U64} (hx : LoopReach m K.ksb r va x) (hI : LkI Tb Lv x) (hl : x.2.2 > 0#u64) :
    L.mem σ x.2.1 = m x.2.1 := by
  obtain ⟨-, -, p, hp, -, o, ho, h8, e⟩ := hI
  have hne : x.2.2 ≠ 0#u64 := fun h0 => by rw [h0] at hl; simp at hl
  rw [e]
  refine hag.ptw _ ⟨p, Or.inr hp, o, ho, h8, rfl⟩ fun h => h.2.1 (Or.inr (Or.inr ?_))
  exact ⟨r, va, x.1, x.2.2, hr, by rw [← e]; exact hx, hne⟩

/-- A reached `LkI` state's slot read at a level `> 0` agrees (a `WalkW` word of a table). -/
theorem gate_slot (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAg st K m σ) {r va : U64} (hr : NamedM m K.ksb r)
    {x : U64 × U64 × U64} (hx : LoopReach m K.ksb r va x) (hI : LkI Tb Lv x) (hl : x.2.2 > 0#u64) :
    L.mem σ x.2.1 = m x.2.1 :=
  gate_slotT hV (GateAgT.of hV hag) hr hx hI hl

/-- (gen 11) `reach_lkI` over the walk-word agreement `GateAgT`. -/
theorem reach_lkIT (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAgT st K Pp Tb m σ) {r va : U64} (hr : NamedM m K.ksb r)
    {x : U64 × U64 × U64} (hx : LoopReach m K.ksb r va x) : LkI Tb Lv x := by
  obtain ⟨x0, he, h1, h2, hR⟩ := hx
  obtain ⟨asid, hi, hn⟩ := hr
  obtain ⟨hrT, h0⟩ := (named_tbT hV hag (r := r) (hi := hi)).2 hn
  have hr' : NamedM m K.ksb r := ⟨asid, hi, hn⟩
  induction hR with
  | refl =>
    obtain ⟨a, b, c⟩ := x0
    simp only at h1 h2 he
    subst h1 h2
    exact lkI_root hV hrT h0 he
  | @tail y z hR' hst ih =>
    have hy := ih
    have hreach : LoopReach m K.ksb r va y := ⟨x0, he, h1, h2, hR'⟩
    have eb := body_congr (m1 := L.mem σ) (m2 := m) (k := K.ksb) (va := va) (sh := y.1) (sl := y.2.1) (lv := y.2.2)
      (fun hl => gate_slotT hV hag hr' hreach hy hl)
    have hc : vspace.lookup_pt_slot_loop.body memSt (L.mem σ, K.ksb) va y.1 y.2.1 y.2.2 = ok (ControlFlow.cont z) := by
      rw [eb]; exact hst
    exact ((post_of_ok (lpsl_body_spec hV.ty (k := K.ksb) (va := va) hy) hc).1 z rfl).1

/-- **Every loop state the walk reaches in `m` from a named root is a `LkI` state.** -/
theorem reach_lkI (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAg st K m σ) {r va : U64} (hr : NamedM m K.ksb r)
    {x : U64 × U64 × U64} (hx : LoopReach m K.ksb r va x) : LkI Tb Lv x :=
  reach_lkIT hV (GateAgT.of hV hag) hr hx

/-- (gen 11) `reach_step` over the walk-word agreement `GateAgT`. -/
theorem reach_stepT (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAgT st K Pp Tb m σ) {r va : U64} (hr : NamedM m K.ksb r)
    {x : U64 × U64 × U64} (hx : LoopReach m K.ksb r va x) :
    vspace.lookup_pt_slot_loop.body memSt (L.mem σ, K.ksb) va x.1 x.2.1 x.2.2 =
      vspace.lookup_pt_slot_loop.body memSt (m, K.ksb) va x.1 x.2.1 x.2.2 ∧
    vspace.lookup_pt_slot_loop.body memSt (m, K.ksb) va x.1 x.2.1 x.2.2 ⦃ c =>
      (∀ y, c = ControlFlow.cont y → LkI Tb Lv y ∧ y.2.2.val < x.2.2.val) ∧
        (∀ z, c = ControlFlow.done z → z = (x.1, x.2.1)) ⦄ := by
  have hI := reach_lkIT hV hag hr hx
  have eb := body_congr (m1 := L.mem σ) (m2 := m) (k := K.ksb) (va := va) (sh := x.1) (sl := x.2.1) (lv := x.2.2)
    (fun hl => gate_slotT hV hag hr hx hI hl)
  refine ⟨eb, ?_⟩
  rw [← eb]
  exact lpsl_body_spec hV.ty hI

/-- The cont / done facts of the `m`-loop at a reached state. -/
theorem reach_step (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAg st K m σ) {r va : U64} (hr : NamedM m K.ksb r)
    {x : U64 × U64 × U64} (hx : LoopReach m K.ksb r va x) :
    vspace.lookup_pt_slot_loop.body memSt (L.mem σ, K.ksb) va x.1 x.2.1 x.2.2 =
      vspace.lookup_pt_slot_loop.body memSt (m, K.ksb) va x.1 x.2.1 x.2.2 ∧
    vspace.lookup_pt_slot_loop.body memSt (m, K.ksb) va x.1 x.2.1 x.2.2 ⦃ c =>
      (∀ y, c = ControlFlow.cont y → LkI Tb Lv y ∧ y.2.2.val < x.2.2.val) ∧
        (∀ z, c = ControlFlow.done z → z = (x.1, x.2.1)) ⦄ :=
  reach_stepT hV (GateAgT.of hV hag) hr hx

/-- (gen 11) `walk_agree` over the walk-word agreement `GateAgT`. -/
theorem walk_agreeT (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAgT st K Pp Tb m σ) {r va : U64} (hr : NamedM m K.ksb r) :
    vspace.lookup_pt_slot st σ r va = vspace.lookup_pt_slot memSt (m, K.ksb) r va := by
  rw [lookup_pt_slot_mem, hV.ksb]
  unfold vspace.lookup_pt_slot
  refine bind_guard_congr rfl fun sl hsl => ?_
  refine bind_guard_congr ?_ (fun _ _ => rfl)
  unfold vspace.lookup_pt_slot_loop
  refine loop_congr_inv (fun x => x.2.2.val) (LoopReach m K.ksb r va) (fun x hx => (reach_stepT hV hag hr hx).1)
    (fun x y hx hc => ?_) _ ⟨_, hsl, rfl, rfl, Relation.ReflTransGen.refl⟩
  obtain ⟨x0, he, h1, h2, hR⟩ := hx
  exact ⟨⟨x0, he, h1, h2, hR.tail hc⟩, ((post_of_ok (reach_stepT hV hag hr ⟨x0, he, h1, h2, hR⟩).2 hc).1 y rfl).2⟩

/-- **`lookup_pt_slot` from a root named in `m` answers alike at `σ` and in `m`.** -/
theorem walk_agree (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAg st K m σ) {r va : U64} (hr : NamedM m K.ksb r) :
    vspace.lookup_pt_slot st σ r va = vspace.lookup_pt_slot memSt (m, K.ksb) r va :=
  walk_agreeT hV (GateAgT.of hV hag) hr

theorem page_bits_val : vspace.PAGE_BITS.val = 12 := by unfold vspace.PAGE_BITS; rfl

/-- (gen 11) `walk_leaf` over the walk-word agreement `GateAgT`. -/
theorem walk_leafT (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAgT st K Pp Tb m σ) {r va e : U64} (hr : NamedM m K.ksb r)
    (h : vspace.lookup_pt_slot memSt (m, K.ksb) r va = ok { slot := e, shift := vspace.PAGE_BITS }) :
    ∃ q ∈ Tb, Lv q = 3 ∧ ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ e = wa q o := by
  unfold vspace.lookup_pt_slot at h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  have hQ := loop_ok_inv (g := fun x : U64 × U64 × U64 =>
      vspace.lookup_pt_slot_loop.body memSt (m, K.ksb) va x.1 x.2.1 x.2.2) (fun x => x.2.2.val)
    (LoopReach m K.ksb r va) (fun z => ∃ lv : U64, LkI Tb Lv (z.1, z.2, lv))
    (fun x y hx hc => by
      obtain ⟨x0, he, h1, h2, hR⟩ := hx
      exact ⟨⟨x0, he, h1, h2, hR.tail hc⟩, ((post_of_ok (reach_stepT hV hag hr ⟨x0, he, h1, h2, hR⟩).2 hc).1 y rfl).2⟩)
    (fun x z hx hc => by
      have ez := (post_of_ok (reach_stepT hV hag hr hx).2 hc).2 z rfl
      subst ez
      exact ⟨x.2.2, reach_lkIT hV hag hr hx⟩)
    _ ⟨_, hsl, rfl, rfl, Relation.ReflTransGen.refl⟩ z (by unfold vspace.lookup_pt_slot_loop at hz; exact hz)
  obtain ⟨lv, hl3, hsh, q, hq, hlv, o, ho, h8, ee⟩ := hQ
  obtain ⟨sh, e'⟩ := z
  have e2 := ok_inj_ff h
  simp only [vspace.PtSlot.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  simp only at hsh ee hlv
  rw [page_bits_val] at hsh
  exact ⟨q, hq, by omega, o, ho, h8, ee⟩

/-- The `m`-walk from a named root that ends at shift `PAGE_BITS` ends at a leaf entry. -/
theorem walk_leaf (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAg st K m σ) {r va e : U64} (hr : NamedM m K.ksb r)
    (h : vspace.lookup_pt_slot memSt (m, K.ksb) r va = ok { slot := e, shift := vspace.PAGE_BITS }) :
    ∃ q ∈ Tb, Lv q = 3 ∧ ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ e = wa q o :=
  walk_leafT hV (GateAgT.of hV hag) hr h

/-- (gen 11) `ptesR_sub` over the walk-word agreement `GateAgT`. -/
theorem ptesR_subT (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAgT st K Pp Tb m σ) :
    ∀ e ∈ ptesR K m, ∃ q ∈ Tb, Lv q = 3 ∧ ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ e = wa q o := by
  rintro e ⟨⟨r, hr, va, hw⟩, -⟩
  exact walk_leafT hV hag hr hw

/-- **Every word of the convention is a leaf entry** (a word of a level-3 table of `Tb`). -/
theorem ptesR_sub (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAg st K m σ) :
    ∀ e ∈ ptesR K m, ∃ q ∈ Tb, Lv q = 3 ∧ ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ e = wa q o :=
  ptesR_subT hV (GateAgT.of hV hag)

/-- (gen 11) `leaf_not_walkW` over the walk-word agreement `GateAgT`. -/
theorem leaf_not_walkWT (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAgT st K Pp Tb m σ) {e : U64}
    (hl : ∃ q ∈ Tb, Lv q = 3 ∧ ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ e = wa q o) : ¬ WalkW K.ksb m e := by
  obtain ⟨q, hq, hq3, o, ho, h8, rfl⟩ := hl
  rintro (hj | ⟨asid, i1, pool, hi1, ht, hne, he⟩ | ⟨r, va, sh, lv, hr, hx, hlv⟩)
  · exact hV.asw _ ⟨q, Or.inr hq, o, ho, h8, rfl⟩ hj
  · rw [asid_table_mem] at ht
    have ep := ok_inj_ff ht
    subst ep
    have hP := (gate_poolT hV hag hi1 hne).1
    have hm := and511 asid
    exact page_ne hV (Or.inr hq) (Or.inl hP) (fun e => hV.pt _ hP (e ▸ hq)) ho
      (by rw [mul8_val hm]; omega) he
  · obtain ⟨-, -, p, hp, hpl, o', ho', -, e'⟩ := reach_lkIT hV hag hr hx
    simp only at hpl e'
    have hl0 : lv.val ≠ 0 := fun h0 => hlv (UScalar.eq_of_val_eq (by simpa using h0))
    exact page_ne hV (Or.inr hq) (Or.inr hp) (fun e => by subst e; omega) ho ho' e'

/-- **A leaf entry is no word a walk in `m` reads before the leaf.** -/
theorem leaf_not_walkW (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAg st K m σ) {e : U64}
    (hl : ∃ q ∈ Tb, Lv q = 3 ∧ ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ e = wa q o) : ¬ WalkW K.ksb m e :=
  leaf_not_walkWT hV (GateAgT.of hV hag) hl

/-- (gen 11) `ptesR_of_run` over the walk-word agreement `GateAgT`. -/
theorem ptesR_of_runT (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAgT st K Pp Tb m σ) {asid r va e : U64} {hi : Bool}
    (hf : vspace.unmap_root st σ asid = ok (some (r, hi)))
    (hl : vspace.lookup_pt_slot st σ r va = ok { slot := e, shift := vspace.PAGE_BITS }) : e ∈ ptesR K m := by
  have hn : vspace.unmap_root memSt (m, K.ksb) asid = ok (some (r, hi)) := by
    rw [← (named_tbT hV hag (r := r) (hi := hi)).1]; exact hf
  have hrN : NamedM m K.ksb r := ⟨asid, hi, hn⟩
  have hw : vspace.lookup_pt_slot memSt (m, K.ksb) r va = ok { slot := e, shift := vspace.PAGE_BITS } := by
    rw [← walk_agreeT hV hag hrN]; exact hl
  have hleaf := walk_leafT hV hag hrN hw
  obtain ⟨q, hq, hq3, o, ho, h8, rfl⟩ := hleaf
  have hb : PtW (Pp ∪ Tb) (wa q o) := ⟨q, Or.inr hq, o, ho, h8, rfl⟩
  obtain ⟨hreg, hu, hvc⟩ := hV.gate _ hb
  refine ⟨⟨r, hrN, va, hw⟩, leaf_not_walkWT hV hag ⟨q, hq, hq3, o, ho, h8, rfl⟩, hreg, ?_, hu, hvc,
    fun o' ho' => hV.ks _ ⟨q, hq, o, ho, h8, rfl⟩ o' ho'⟩
  have a := (hV.al q (Or.inr hq)).1
  unfold Aligned
  rw [ptw_val hV (Or.inr hq) ho]
  omega

/-- **The entry a run finds at `σ` is a convention word** (x86_64 `ptesR_of_run`, `PtePlanLocked`'s [J] half for
the runs that write): `unmap_root` at `σ` named the root and `lookup_pt_slot` at `σ` reached shift `PAGE_BITS`. -/
theorem ptesR_of_run (hV : VsLayA st K Pp Tb Lv σ) (hag : GateAg st K m σ) {asid r va e : U64} {hi : Bool}
    (hf : vspace.unmap_root st σ asid = ok (some (r, hi)))
    (hl : vspace.lookup_pt_slot st σ r va = ok { slot := e, shift := vspace.PAGE_BITS }) : e ∈ ptesR K m :=
  ptesR_of_runT hV (GateAgT.of hV hag) hf hl

end lay

end Fl4ProofsA64.P2.E2EP
