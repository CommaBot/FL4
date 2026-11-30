/-
P1 (aarch64, gen 161): **Stage-2 (EPT) arms, part 1** (Architect ruling of 16:46Z): the Stage-2 VSpace cap's decode
to `ArmQIAt ∧ TabKeepOrZero`, and the Stage-2 table typing at the decode state with its walks.

Source (crates/fl4-core/src/arch/aarch64/ept.rs; vspace.rs):
* `decode` (371–423, `syscall.rs:154` sends every `Ept` cap here): the label, the two arguments, `s2_ipa_bits`,
  `root` (`find`: the ASID's pool entry with tag 1, the root its untagged value), `lookup_slot`, one descriptor
  read; every error leaves the state unchanged; the success / no-leaf paths restart the caller and call the arch's
  `cache_op`. Its only store write is the restart, so the arm reads no VSpace typing.
* `geom` (42–50): IPA width `≤ 42` → 3 levels, top shift 30, **top mask 1023** (the concatenated 8 KiB root: its
  walk reads `root + 8·i`, `i < 1024`, i.e. the granules `root` and `root + 4096`); 44 → 4 levels, mask 31; else 4
  levels, mask 511. `lookup_slot` (129–140) and `unmap_table` (200–232) follow `is_table` descriptors (`shift > 12`,
  `e & 3 = 3`) to `table_of(e) = pptr(e & ADDR_MASK)` at most `levels − 1` times, one level down each (mask 511).

* `ept.decode.armQ`, top **`syscall.decode_invocation.ept_armQIAt`** (an `Ept` cap, every label): QueueDecEpt's
  `ept.decode.dec` walk (`eptT`) with its `Cur0` restart replaced by MdbVsFlQ's `restart_armQ`.
* (ruling item 1) **`S2DecTy st Pp Te Re n s`**: the Stage-2 table typing at geometry `n` (QueueS2Ty's `s2lv n`
  levels) over 4 KiB granules `Te` (a ghost set, `Te ⊆ Pt` where it is used) with remaining depth `Re`:
  - `root`: a pool entry of `Pp` with tag 1 names a root whose **two** granules `r`, `r + 4096` are in `Te`, both
    at remaining depth `s2lv n − 1` (an `ArmStage2VSpace` object is 13 bits for every geometry; S1A's `PtHG`
    covers both granules by one `.other 13` object);
  - `desc`: in a granule of `Te` with `Re > 0`, a descriptor with `e & 3 = 3` names a granule of `Te` one level
    down. Leaf descriptors with `e & 3 = 3` sit at `Re = 0` (shift 12), where nothing is asked; blocks have `e & 3 = 1`.
  It reads only `PtW Pp` and `PtW Te` words: `S2DecTy.keep` along a `VsKeep` step.
* Walks (geometry `n` the arch's, QueueS2Ty's [P] `ArchPlat`): `s2_slot` (an entry of the 8 KiB root is a word of one
  of its granules), **`ept.find.d`**, **`ept.lookup_slot_loop.d`** / **`ept.lookup_slot.d`** (invariant `EkS`),
  **`ept.unmap_table_loop.d`** (invariant `UtS`), **`ept.unmap.zD`**, **`ept.unmap_table.zD`** (unchanged, or one
  `PtW Te` word written `0`), **`vspace.unmap_page_table.zS`** (all three branches, tag 1 included: one `PtW (Tb ∪ Te)`
  word written `0`).

Why the typing is stated at a geometry `n` (stop-first finding F4 of gen 161): a 4-level walk over a 3-level tree
follows a level-3 page descriptor (`e & 3 = 3`) at shift 21 and ends in a frame, so no geometry-free clause both holds
on reachable states and keeps the walk in `Pt`; the walk reads `Arch::s2_ipa_bits`, so the arm needs the platform
constant ([P] `ArchPlat ar`) and the clause at that constant.

Named premises: QueueS2Ty's [P] `ArchPlat.s2_ipa_bits_const` (existing; the walks take `hPl`). Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbVsMapC
import Fl4ProofsA64.P1.QueueDecEpt
import Fl4ProofsA64.P1.QueueS2Ty
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The `Ept` cap's decode -/

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errQ" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 E0
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, lift,
      error.illegal, error.truncated, error.range, error.invalid_cap, error.invalid_arg]
     first | exact E0 | exact (WP.spec_ok _).2 E0))

/-- One step of `ept::decode`'s walk with the restart to `ArmQIAt` (QueueDecEpt's `eptOne`). -/
syntax "eptOneQ" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| eptOneQ) => `(tactic| first
      | refine WP.spec_bind rst fun s1 h1 => ?_
      | refine spec_ite (fun _ => ?_) (fun _ => ?_)
      | (step with sched.cur_thread.spec as ⟨ct, ect⟩
         have e : ct = L.curW s := ect
         subst e)
      | refine WP.spec_bind (Pₘ := fun _ => True) (by eptT) fun _ _ => ?_
      | (refine WP.spec_bind (P0.ept.root.p0 st s _ _ hS) fun r _ => ?_
         rcases r with ⟨r1, asid⟩ | e <;> (try simp only [irq_branch_ok, bind_ok])))

/-- `ept::decode`'s walk: error leaves, the restarted leaf, or one step and on. -/
syntax "eptRQ" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| eptRQ) => `(tactic| first
      | exact (WP.spec_ok _).2 h1
      | errQ
      | (eptOneQ <;> eptRQ))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`ept::decode` to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem ept.decode.armQ (hA : P0.ArchTotal ar) {s : S} {cap0 : capability.Cap} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap0 extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (a : A) (lbl len : U64) (c : capability.Cap)
    (sl buf : U64) :
    ept.decode st ar s a lbl len c sl buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s :=
    ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s)
  have rst := sched.set_thread_state.restart_armQ I D P B Y hks
  unfold ept.decode
  simp only [lift, bind_ok]
  eptRQ

/-- **An `Ept` cap, every label, to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.ept_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {p l : U64} {m : Bool} {ad v : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Ept p l m ad v) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (a : A) (lbl len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Ept p l m ad v) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  try dsimp only
  exact ept.decode.armQ hA I D P B Y hks a lbl len _ slot buf

/-! ## The Stage-2 typing at the decode state -/

/-- **The Stage-2 table typing at geometry `n`** (module docstring; ruling item 1). -/
structure S2DecTy (st : machine.Store S) [L : LawfulStore st] (Pp Te : Set U64) (Re : U64 → Nat) (n : U64) (s : S) :
    Prop where
  root : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (L.mem s (wa p o) &&& 3#u64) = 1#u64 →
    (L.mem s (wa p o) &&& ~~~3#u64) ∈ Te ∧ Re (L.mem s (wa p o) &&& ~~~3#u64) + 1 = s2lv n ∧
      wa (L.mem s (wa p o) &&& ~~~3#u64) 4096#u64 ∈ Te ∧
      Re (wa (L.mem s (wa p o) &&& ~~~3#u64) 4096#u64) + 1 = s2lv n
  desc : ∀ p ∈ Te, 0 < Re p → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (L.mem s (wa p o) &&& 3#u64) = 3#u64 →
    wa (L.mem s (wa p o) &&& ept.ADDR_MASK) layout.PPTR_BASE ∈ Te ∧
      Re (wa (L.mem s (wa p o) &&& ept.ADDR_MASK) layout.PPTR_BASE) + 1 = Re p

section s2
variable {kb n : U64} {Pp Tb Te : Set U64} {Lv Re : U64 → Nat}

/-- **`S2DecTy` along a `VsKeep` step** (pools and Stage-2 granules inside `Pt`). -/
theorem S2DecTy.keep (hPp : Pp ⊆ Pt) (hTe : Te ⊆ Pt) {s s' : S} (h : S2DecTy st Pp Te Re n s)
    (k : VsKeep st kb Pt s s') : S2DecTy st Pp Te Re n s' := by
  refine ⟨fun p hp o ho h8 h1 => ?_, fun p hp hr o ho h8 h3 => ?_⟩
  · rw [k _ (Or.inl (ptw_mono hPp ⟨p, hp, o, ho, h8, rfl⟩))] at h1 ⊢
    exact h.root p hp o ho h8 h1
  · rw [k _ (Or.inl (ptw_mono hTe ⟨p, hp, o, ho, h8, rfl⟩))] at h3 ⊢
    exact h.desc p hp hr o ho h8 h3

/-- An offset `≥ 4096` of `t` is the offset `− 4096` of `t + 4096`. -/
theorem wa_gran2 (t o : U64) (h : 4096 ≤ o.val) :
    wa t o = wa (wa t 4096#u64) (core.num.U64.wrapping_sub o 4096#u64) := by
  have ht : t.val ≤ 18446744073709551615 := by scalar_tac
  have hoo : o.val ≤ 18446744073709551615 := by scalar_tac
  have hs : UScalar.size UScalarTy.U64 = 18446744073709551616 := by simp [U64.size_def, U64.numBits]
  have h4 : (4096#u64 : U64).val = 4096 := by simp
  apply UScalar.eq_of_val_eq
  simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_sub_val_eq, hs, h4]
  omega

/-- **An entry of an 8 KiB root (offset `≤ 8184`) is a word of one of its granules** (the offset `< 4096`, or the
second granule typed at the same depth). -/
theorem s2_slot {t o : U64} {k : Nat} (ht : t ∈ Te) (hre : Re t = k) (h8 : o.val % 8 = 0) (ho : o.val ≤ 8184)
    (h2 : o.val < 4096 ∨ (wa t 4096#u64 ∈ Te ∧ Re (wa t 4096#u64) = k)) :
    ∃ q ∈ Te, Re q = k ∧ ∃ o' : U64, o'.val < 4096 ∧ o'.val % 8 = 0 ∧ wa t o = wa q o' := by
  by_cases hlt : o.val < 4096
  · exact ⟨t, ht, hre, o, hlt, h8, rfl⟩
  · obtain ⟨hT, hR⟩ := h2.resolve_left hlt
    have hoo : o.val ≤ 18446744073709551615 := by scalar_tac
    have hv : (core.num.U64.wrapping_sub o 4096#u64).val = o.val - 4096 := by
      simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
    exact ⟨_, hT, hR, _, by rw [hv]; omega, by rw [hv]; omega, wa_gran2 t o (by omega)⟩

set_option maxHeartbeats 2000000 in
/-- **`ept::find` returns a Stage-2 root both of whose granules are in `Te`** (depth `s2lv n − 1`). -/
theorem ept.find.d {s : S} (h : VsTy st kb Pp Tb Lv s) (h2 : S2DecTy st Pp Te Re n s) (hk : L.ksb s = kb)
    (asid : U64) :
    ept.find st s asid ⦃ r => ∀ r1, r = .Ok r1 → r1 ∈ Te ∧ Re r1 + 1 = s2lv n ∧ wa r1 4096#u64 ∈ Te ∧
      Re (wa r1 4096#u64) + 1 = s2lv n ⦄ := by
  unfold ept.find
  refine WP.spec_bind (vspace.find_asid_raw.ty h hk asid) fun r hr => ?_
  rcases r with r1 | e
  · obtain ⟨p, hp, o, ho, h8, er, hr0⟩ := hr r1 rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, rtag, rs2]
    split
    · exact (WP.spec_ok _).2 fun r e => by cases e
    · rename_i h1
      have h1' : (r1 &&& 3#u64) = 1#u64 := by apply UScalar.eq_of_val_eq; simpa using h1
      have hR := h2.root p hp o ho h8 (by rw [← er]; exact h1')
      rw [← er] at hR
      refine (WP.spec_ok _).2 fun r e => ?_
      cases e
      exact hR
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 fun r e => by cases e

/-- The loop invariant of `lookup_slot_loop`: the slot is a word of a granule of `Te` whose depth is `rem`. -/
abbrev EkS (Te : Set U64) (Re : U64 → Nat) (x : U64 × U64 × U64) : Prop :=
  ∃ p ∈ Te, Re p = x.2.2.val ∧ ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ x.2.1 = wa p o

set_option maxHeartbeats 2000000 in
/-- **The Stage-2 walk stays in `Te`** (`S2DecTy`). -/
theorem ept.lookup_slot_loop.d {s : S} (h2 : S2DecTy st Pp Te Re n s) (ipa shift slot rem : U64)
    (hi : EkS Te Re (shift, slot, rem)) :
    ept.lookup_slot_loop st s ipa shift slot rem ⦃ r => PtW Te r.2 ⦄ := by
  unfold ept.lookup_slot_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.val) (inv := EkS Te Re)
  · rintro ⟨sh, sl, rm⟩ ⟨p, hp, hre, o, ho, h8, e⟩
    simp only at hre e
    subst e
    dsimp only
    unfold ept.lookup_slot_loop.body
    split
    · rename_i hpos
      have hpos' : 0 < rm.val := by first | simpa using hpos | scalar_tac
      rw [L.read_eq, bind_ok]
      refine WP.spec_bind (ept.is_table.tag _ sh) fun b hb => ?_
      split
      · rename_i hbt
        obtain ⟨hT, hR⟩ := h2.desc p hp (by omega) o ho h8 (hb hbt)
        step as ⟨rm1, hrm1⟩
        simp only [lift, bind_ok, ept.table_of, layout.pptr]
        refine WP.spec_bind (ept.entry_addr.off _ ipa _ 511#u64 (by simp)) fun sl1 ⟨o1, ho1, h81, e1⟩ => ?_
        have h511 : (511#u64 : U64).val = 511 := by simp
        rw [h511] at ho1
        refine (WP.spec_ok _).2 ⟨⟨_, hT, ?_, o1, by omega, h81, e1⟩, ?_⟩
        · simp only; omega
        · show rm1.val < rm.val
          omega
      · exact (WP.spec_ok _).2 ⟨p, hp, o, ho, h8, rfl⟩
    · exact (WP.spec_ok _).2 ⟨p, hp, o, ho, h8, rfl⟩
  · exact hi

/-- **`ept::lookup_slot` from a Stage-2 root** (both granules in `Te` at depth `s2lv n − 1`) finds a `PtW Te`
word. -/
theorem ept.lookup_slot.d {s : S} (h2 : S2DecTy st Pp Te Re n s) {root : U64} (hr : root ∈ Te)
    (hre : Re root + 1 = s2lv n) (hr2 : wa root 4096#u64 ∈ Te) (hre2 : Re (wa root 4096#u64) + 1 = s2lv n)
    (ipa : U64) :
    ept.lookup_slot st s root ipa n ⦃ lu => PtW Te lu.slot ⦄ := by
  unfold ept.lookup_slot
  refine WP.spec_bind (ept.geom.v n) fun g ⟨hl, hm, hm'⟩ => ?_
  refine WP.spec_bind (ept.entry_addr.off root ipa g.top_shift g.top_mask hm') fun sl ⟨o, ho, h8, e⟩ => ?_
  simp only [lift, bind_ok]
  have h3 := s2lv_ge n
  have hsub := wsub1_le (x := g.levels) (by omega)
  obtain ⟨q, hq, hqr, o', ho', h8', e'⟩ := s2_slot (Re := Re) hr rfl h8 (by omega) (Or.inr ⟨hr2, by omega⟩)
  have hi : EkS Te Re (g.top_shift, sl, core.num.U64.wrapping_sub g.levels 1#u64) :=
    ⟨q, hq, by simp only; rw [hsub, hqr]; omega, o', ho', h8', by rw [e, e']⟩
  refine WP.spec_bind (ept.lookup_slot_loop.d h2 ipa _ sl _ hi) ?_
  rintro ⟨sh, sl1⟩ hs
  exact (WP.spec_ok _).2 hs

/-- The loop invariant of `unmap_table_loop`: the table is a granule of `Te` at depth `rem`; the mask is `≤ 511`,
or `≤ 1023` with the second granule typed too. -/
abbrev UtS (Te : Set U64) (Re : U64 → Nat) (x : U64 × U64 × U64 × U64) : Prop :=
  x.1 ∈ Te ∧ Re x.1 = x.2.2.2.val ∧ x.2.2.1.val ≤ 1023 ∧
    (x.2.2.1.val ≤ 511 ∨ (wa x.1 4096#u64 ∈ Te ∧ Re (wa x.1 4096#u64) = x.2.2.2.val))

set_option maxHeartbeats 2000000 in
/-- **The `unmap_table` walk stays in `Te`**: a found slot is a `PtW Te` word. -/
theorem ept.unmap_table_loop.d {s : S} (h2 : S2DecTy st Pp Te Re n s) (ipa pt table shift mask rem : U64)
    (hi : UtS Te Re (table, shift, mask, rem)) :
    ept.unmap_table_loop st s ipa pt table shift mask rem ⦃ r => ∀ sl, r = some sl → PtW Te sl ⦄ := by
  unfold ept.unmap_table_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.2.val) (inv := UtS Te Re)
  · rintro ⟨t, sh, m, rm⟩ ⟨ht, hre, hm', h2'⟩
    simp only at ht hre hm' h2'
    dsimp only
    unfold ept.unmap_table_loop.body
    split
    · rename_i hpos
      have hpos' : 0 < rm.val := by first | simpa using hpos | scalar_tac
      refine WP.spec_bind (ept.entry_addr.off t ipa sh m hm') fun sl hsl => ?_
      obtain ⟨o, ho, h8, e⟩ := hsl
      obtain ⟨q, hq, hqr, o', ho', h8', e'⟩ :=
        s2_slot ht hre h8 (by omega) (h2'.imp (fun _ => by omega) id)
      subst e
      rw [e', L.read_eq, bind_ok]
      refine WP.spec_bind (ept.is_table.tag _ sh) fun b hb => ?_
      have hw : PtW Te (wa q o') := ⟨q, hq, o', ho', h8', rfl⟩
      split
      · rename_i hbt
        obtain ⟨hT', hR'⟩ := h2.desc q hq (by omega) o' ho' h8' (hb hbt)
        simp only [lift, bind_ok, ept.table_of, layout.pptr]
        split
        · exact (WP.spec_ok _).2 fun sl e' => by cases e'; exact hw
        · try simp only [lift, bind_ok]
          step as ⟨rm1, hrm1⟩
          try simp only [lift, bind_ok]
          try rw [WP.spec_ok]
          try dsimp only
          have h511 : (511#u64 : U64).val = 511 := by simp
          first
            | refine ⟨hT', ?_, ?_, Or.inl ?_, ?_⟩
            | refine ⟨hT', ?_, ?_, Or.inl ?_⟩
            | refine ⟨hT', ?_, ?_, ?_⟩
            | refine ⟨hT', ?_⟩
          all_goals first | omega | (simp only [h511]; omega) | (simp only; omega) | simp [h511] |
            (left; simp [h511]) | (refine ⟨?_, ?_⟩ <;> first | omega | simp [h511] | (simp only; omega))
      · exact (WP.spec_ok _).2 fun sl e' => by cases e'
    · exact (WP.spec_ok _).2 fun sl e' => by cases e'
  · exact hi

end s2

section wr
variable {kb : U64} {Pp Tb Te : Set U64} {Lv Re : U64 → Nat}

set_option maxHeartbeats 2000000 in
/-- **`ept::unmap`** at a `VsTy ∧ S2DecTy` state (the platform's geometry): unchanged, or one `PtW Te` word
written `0`. -/
theorem ept.unmap.zD (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (h : VsTy st kb Pp Tb Lv s)
    (h2 : S2DecTy st Pp Te Re hPl.ipa s) (hk : L.ksb s = kb) (a : A) (asid ipa ptr shift : U64) (it : Bool) :
    ept.unmap st ar s a asid ipa ptr shift it ⦃ r => Wr0 st Te s r.1 ⦄ := by
  have hS' : P0.StoreTotal st := L.total
  unfold ept.unmap
  refine WP.spec_bind (ept.find.d h h2 hk asid) fun r hr => ?_
  rcases r with r1 | e
  · obtain ⟨hT, hre, hT2, hre2⟩ := hr r1 rfl
    try dsimp only
    rw [hPl.ipa_eq a, bind_ok]
    refine WP.spec_bind (ept.lookup_slot.d h2 hT hre hT2 hre2 ipa) fun lu hlu => ?_
    split
    · exact (WP.spec_ok _).2 (Wr0.refl _)
    step with LawfulStore.read_spec as ⟨e, _⟩
    refine WP.spec_bind (P0.ept.is_leaf.p0 e lu.shift) fun b _ => ?_
    split
    · refine WP.spec_bind (P0.ept.leaf_base.p0 e lu.shift) fun lb _ => ?_
      refine WP.spec_bind (P0.layout.paddr.p0 ptr) fun pa _ => ?_
      split
      · exact (WP.spec_ok _).2 (Wr0.refl _)
      step with LawfulStore.write_spec as ⟨s1, e1⟩
      refine WP.spec_bind (hA.invalidate_stage2_page a asid ipa) fun a1 _ => ?_
      rw [WP.spec_ok, e1]; exact Or.inr ⟨_, hlu, rfl⟩
    · exact (WP.spec_ok _).2 (Wr0.refl _)
  · exact (WP.spec_ok _).2 (Wr0.refl _)

set_option maxHeartbeats 2000000 in
/-- **`ept::unmap_table`** at a `VsTy ∧ S2DecTy` state (the platform's geometry): unchanged, or one `PtW Te` word
written `0`. -/
theorem ept.unmap_table.zD (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (h : VsTy st kb Pp Tb Lv s)
    (h2 : S2DecTy st Pp Te Re hPl.ipa s) (hk : L.ksb s = kb) (a : A) (asid ipa pt : U64) :
    ept.unmap_table st ar s a asid ipa pt ⦃ r => Wr0 st Te s r.1 ⦄ := by
  have hS' : P0.StoreTotal st := L.total
  unfold ept.unmap_table
  refine WP.spec_bind (ept.find.d h h2 hk asid) fun r hr => ?_
  rcases r with r1 | e
  · obtain ⟨hT, hre, hT2, hre2⟩ := hr r1 rfl
    try dsimp only
    rw [hPl.ipa_eq a, bind_ok]
    refine WP.spec_bind (ept.geom.v hPl.ipa) fun g ⟨hl, hm, hm'⟩ => ?_
    simp only [lift, bind_ok]
    have h3 := s2lv_ge hPl.ipa
    have hsub := wsub1_le (x := g.levels) (by omega)
    have hi : UtS Te Re (r1, g.top_shift, g.top_mask, core.num.U64.wrapping_sub g.levels 1#u64) :=
      ⟨hT, by simp only; rw [hsub]; omega, hm', Or.inr ⟨hT2, by simp only; rw [hsub]; omega⟩⟩
    refine WP.spec_bind (ept.unmap_table_loop.d h2 ipa pt _ _ _ _ hi) fun found hf => ?_
    rcases found with _ | sl
    · exact (WP.spec_ok _).2 (Wr0.refl _)
    · try dsimp only
      step with LawfulStore.write_spec as ⟨s1, e1⟩
      refine WP.spec_bind (hA.invalidate_stage2_vmid a asid) fun a1 _ => ?_
      rw [WP.spec_ok, e1]; exact Or.inr ⟨_, hf sl rfl, rfl⟩
  · exact (WP.spec_ok _).2 (Wr0.refl _)

set_option maxHeartbeats 4000000 in
/-- **`unmap_page_table` at a `VsDecTy ∧ S2DecTy` state, all three branches** (tag 1 → `ept::unmap_table`):
unchanged, or one `PtW (Tb ∪ Te)` word written `0`. MdbVsMapC's `zD` without `NoS2At`. -/
theorem vspace.unmap_page_table.zS (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S}
    (h : VsDecTy st kb Pp Tb Lv s) (h2 : S2DecTy st Pp Te Re hPl.ipa s) (hk : L.ksb s = kb) (a : A)
    (asid vaddr pt : U64) :
    vspace.unmap_page_table st ar s a asid vaddr pt ⦃ r => Wr0 st (Tb ∪ Te) s r.1 ⦄ := by
  obtain ⟨r, hr⟩ := DPF.spec_tot (P0.vspace.find_asid_raw.p0 st s asid L.total)
  have hty := vspace.find_asid_raw.ty h.ty hk asid
  rw [hr, WP.spec_ok] at hty
  unfold vspace.unmap_page_table
  rw [hr, bind_ok]
  rcases r with r1 | e
  · obtain ⟨p, hp, o, ho, h8, er, hr0⟩ := hty r1 rfl
    have hpl := h.ty.pool p hp o ho h8 (by rw [← er]; exact hr0)
    have hn3 := h.noTag3 p hp o ho h8 (by rw [← er]; exact hr0)
    have hhi := h.high511 p hp o ho h8 (by rw [← er]; exact hr0)
    rw [← er] at hpl hn3 hhi
    simp only [lift, bind_ok, rtag, rs2, rhigh]
    split
    · exact WP.spec_mono (ept.unmap_table.zD hA hPl h.ty h2 hk a asid vaddr pt) fun r w =>
        Wr0.mono Set.subset_union_right w
    · rename_i hn1
      have htg : (r1 &&& 3#u64) = 0#u64 ∨ (r1 &&& 3#u64) = 2#u64 := by
        have hle : (r1 &&& 3#u64).val ≤ 3 := by
          rw [UScalar.val_and]; exact Nat.le_trans Nat.and_le_right (by simp)
        have n1 : (r1 &&& 3#u64).val ≠ 1 := fun e => hn1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        have n3 : (r1 &&& 3#u64).val ≠ 3 := fun e => hn3 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        rcases (by omega : (r1 &&& 3#u64).val = 0 ∨ (r1 &&& 3#u64).val = 2) with e | e
        · exact Or.inl (UScalar.eq_of_val_eq (by rw [e]; rfl))
        · exact Or.inr (UScalar.eq_of_val_eq (by rw [e]; rfl))
      refine WP.spec_bind (Pₘ := fun x : U64 × U64 × U64 => UpI Tb Lv x) ?_ ?_
      · split
        · rename_i h2'
          obtain ⟨hrT, hr0'⟩ := hpl.2 h2'
          have he := hhi h2'
          step as ⟨i1, hi1⟩
          have e1 : i1 = 4088#u64 := UScalar.eq_of_val_eq (by scalar_tac)
          subst e1
          simp only [lift, bind_ok, L.read_eq, vspace.table_of, layout.pptr]
          obtain ⟨hT1, hL1⟩ := h.ty.desc _ hrT (by omega) 4088#u64 (by simp) (by simp) he
          rw [WP.spec_ok]
          refine ⟨by simp, fun _ => ⟨hT1, ?_⟩⟩
          simp only; rw [hL1, hr0']; simp
        · rename_i h2'
          have h0 : (r1 &&& 3#u64) = 0#u64 := htg.resolve_right h2'
          rw [WP.spec_ok]
          refine ⟨by simp, fun _ => ?_⟩
          simp only
          rw [and_not_of r1 3#u64 h0]
          obtain ⟨hT0, hL0⟩ := hpl.1 h0
          exact ⟨hT0, by rw [hL0]; simp⟩
      · rintro ⟨t, sh, lv⟩ hi
        try dsimp only
        refine WP.spec_bind (vspace.unmap_page_table_loop.z h.ty vaddr pt t sh lv hi) fun found hf => ?_
        rcases found with _ | sl
        · exact (WP.spec_ok _).2 (Wr0.refl _)
        · try dsimp only
          step with LawfulStore.write_spec as ⟨s1, e1⟩
          split
          · refine WP.spec_bind (hA.invalidate_high_vspace a _) fun a1 _ => ?_
            rw [WP.spec_ok, e1]; exact Or.inr ⟨_, ptw_mono Set.subset_union_left (hf sl rfl), rfl⟩
          · refine WP.spec_bind (hA.invalidate_asid a asid) fun a1 _ => ?_
            rw [WP.spec_ok, e1]; exact Or.inr ⟨_, ptw_mono Set.subset_union_left (hf sl rfl), rfl⟩
  · exact (WP.spec_ok _).2 (Wr0.refl _)

end wr

end ST
end R
end W7

end

end Fl4ProofsA64.P1
