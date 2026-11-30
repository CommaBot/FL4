/-
P1 (aarch64, gen 59): **the zero free-memory fact `UtZeroA`** (Architect ruling, option (a): no kernel change) and
**the write frame of a `Tcb` creation** read off it.

* **`UtZeroA st OS s`**: every aligned word of the free part `[p + i, p + 2^b)` of every RAM `Untyped p b i false`
  cap held in an `OS` slot reads 0. l4v: Untyped_AI / Invariants_AI `untyped_ranges_zero` (the free part of every
  non-device untyped is zero); x86: P3 BufDefs `UtZero` (over the spec memory). FL4 source: untyped.rs:225–262
  (`reset_untyped` clears `[ptr, ptr + free_index)` before lowering the index), untyped.rs:266–288 (`retype` raises
  the free index past the new objects). Device untypeds are left out as in `ValidUntypedA` (MdbVU).
* Boot: **`UtZeroA.empty`** (all `OS` slots null, as `ValidUntypedA.empty`).
* Transfer: **`UtZeroA.of_ub`** (every `OS` slot after is `UB` an `OS` slot before, memory kept on the free parts
  before), **`UtZeroA.writes`** (a write frame off every RAM free part), **`UtZeroA.capw`** (a write frame of
  cap-slot words `CapW H.tcbs H.omega Sg`: with `ValidUntypedA` and `HeapOK` every such word lies in a heap object,
  so off every RAM free part, `capw_off`), **`obj.Slot.set_cap.uz`**, `UtZeroA.sub`, `UtZeroA.keepC` (memory
  kept off `OS`'s caps: any step whose write frame is `CapW` and keeps the caps).
* **The `Tcb` arm of `create_object`** (objects.rs:447–474, 418–427; the A64 port of x86 P3 UntypedTcb
  `create_tcb_frame`): `regs::init_context` (37 register words from `REGS` = 256, regs.rs), `init_fpu` /
  `debug::init_context` (no-ops on AArch64), `set_domain` (`F + 104`), `set_child_name` (name words from
  `F + 272`), all inside `[t, t + 4096)` and off the affinity word `t + 3520` (**`TFw`**); then **`debug_append`**:
  with the affinity word 0 (`UtZeroA`: the new TCB lies in zeroed free memory), `cpu = 0`, so it writes the new
  TCB's two debug links, the old head's `DEBUG_PREV` word (`dpA head`) and node 0's `DEBUG_TCBS` word.
  **`create_object.tcbW`**: `create_object` of type 1 returns `newCapA` (`Thread`), writes only
  `InWin t 4096 ∪ {nw} ∪ {dpA head}` (`nw` = node 0's `DEBUG_TCBS` word), and leaves `t` in `nw`.

No named premise; new definitions and theorems only.

(gen 75, Architect ruling of 2026-11-28 13:39Z) `TFw` (def body, in place) also leaves out the `YIELD_TO` word
`t + 3472` (`wr_tf` takes `o ≠ 3472`, statement changed in place): a new TCB's `YIELD_TO` stays 0. **`debug_append_v`**
(`DbgWA`: the four words `debug_append` writes; with the old head's `DEBUG_PREV` apart, `DbgSep`, the new TCB's links
and the old head's `debug_prev`) and **`create_object.tcbV`** (`tcbW`'s post with the debug-link values and the kept
`YIELD_TO`); `debug_append_fz` / `create_object.tcbW` are their corollaries (proofs only).

(gen 77, ruling of 2026-11-28 15:06Z) `create_object.tcbV`'s post also gives the new TCB's affinity word 0 (statement
changed in place: off `TFw`, which leaves out `t + 3520`, and off `debug_append`'s words), what MdbLiveS's `DbgS`
needs of the new TCB (`debug_append` links it into core 0's list).

(gen 112, Architect ruling of 2026-11-29 10:27Z, item 1) `TFw` (def body, in place) also leaves out the `IPC_BUFFER`
word `t + 3512` (`wr_tf` takes `o ≠ 3512`, statement changed in place), and `create_object.tcbV`'s post also gives that
word kept (statement changed in place): a new TCB's `IPC_BUFFER` word stays 0 (MdbIpcAl's `IpcAl`).
(gen 138, Architect ruling R2 of 2026-11-30 03:36Z) **`TFwL`** (`TFw` from offset 224) with `wr_tfL`,
`set_reg_tfL`, `init_context_tfL`, `set_domain_tfL`, `child_names_tfL`, `set_child_name_tfL` (the gen-59 bodies,
moved; the `TFw` lemmas are their projections, statements unchanged), and **`create_object.tcbVL`** (`tcbV`'s body,
moved; under `DbgSep` also every word below offset 224 kept: a new TCB's seven cap slots stay zero); `tcbV` is its
projection.

(gen 142) **`TFwK`** (`TFwL` at a QueueRetype `TcbInitK` offset) with `wr_tfK`, `set_reg_tfK`, `init_context_tfK`,
`set_domain_tfK`, `child_names_tfK`, `set_child_name_tfK` (the `…tfL` bodies, moved; the `…tfL` lemmas are their
projections, statements unchanged), **`TcbKA`** and **`create_object.tcbVK`** (`tcbVL`'s body, moved, with the exact
frame `TcbKA`: `TcbInitK` words, node 0's head word, the old head's `DEBUG_PREV`); `tcbVL` is its projection.
-/
import Fl4ProofsA64.P1.MdbVUZ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {Sg : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-- **l4v `untyped_ranges_zero`, A64 form** (module docstring): the free part of every RAM untyped cap of `OS`
reads 0. -/
def UtZeroA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) : Prop :=
  ∀ u ∈ OS, ∀ p b i, capA st s u = .Untyped p b i false → ∀ a : U64, Aligned a → p.val + i.val ≤ a.val →
    a.val < p.val + 2 ^ b.val → L.mem s a = 0#u64

variable {OS : Set U64} {H : Heap}

/-- **Boot**: null `OS` slots. -/
theorem UtZeroA.empty {s : S} (h : ∀ x ∈ OS, capA st s x = .Null) : UtZeroA st OS s :=
  fun u hu p b i hc => by rw [h u hu] at hc; cases hc

theorem UtZeroA.sub {OS' : Set U64} {s : S} (h : UtZeroA st OS s) (hs : OS' ⊆ OS) : UtZeroA st OS' s :=
  fun u hu => h u (hs hu)

/-- **Transfer** (module docstring). -/
theorem UtZeroA.of_ub {OS' : Set U64} {s s' : S} (h : UtZeroA st OS s)
    (hc : ∀ y ∈ OS', ∃ y0 ∈ OS, UB (capA st s' y) (capA st s y0))
    (hm : ∀ y0 ∈ OS, ∀ p b i, capA st s y0 = .Untyped p b i false → ∀ a : U64, Aligned a →
      p.val + i.val ≤ a.val → a.val < p.val + 2 ^ b.val → L.mem s' a = L.mem s a) : UtZeroA st OS' s' := by
  intro u hu p b i hcu a ha h1 h2
  obtain ⟨y0, hy0, hb⟩ := hc u hu
  obtain ⟨i0, hc0, hle⟩ := hb p b i hcu
  rw [hm y0 hy0 p b i0 hc0 a ha (by omega) h2]
  exact h y0 hy0 p b i0 hc0 a ha (by omega) h2

/-- **A write frame off every RAM free part** keeps the fact (caps `UB` the old ones). -/
theorem UtZeroA.writes {s s' : S} {F : U64 → Prop} (h : UtZeroA st OS s) (hw : WritesIn st s s' F)
    (hF : ∀ y0 ∈ OS, ∀ p b i, capA st s y0 = .Untyped p b i false → ∀ w, F w →
      w.val < p.val + i.val ∨ p.val + 2 ^ b.val ≤ w.val)
    (hc : ∀ y ∈ OS, ∃ y0 ∈ OS, UB (capA st s' y) (capA st s y0)) : UtZeroA st OS s' :=
  h.of_ub hc fun y0 hy0 p b i hcy a ha h1 h2 => hw.mem_eq ha fun hFa => by
    rcases hF y0 hy0 p b i hcy a hFa with g | g <;> omega

/-- **Cap-slot words lie off every RAM free part** (`ValidUntypedA.word_off`'s argument for any `CapW` word). -/
theorem capw_off {Sg : Set U64} (hH : HeapOK H) {s : S} (hV : ValidUntypedA st H OS s) {u p b i : U64}
    (hu : u ∈ OS) (hc : capA st s u = .Untyped p b i false) {w : U64} (hw : W7.CapW H.tcbs H.omega Sg w) :
    w.val < p.val + i.val ∨ p.val + 2 ^ b.val ≤ w.val := by
  rcases hw with ⟨t, ht, K, hK, e⟩ | ⟨⟨-, q, k, hq, -, hin⟩, -⟩
  · rw [e, wa_val]
    have ht' : H t = some .tcb := ht
    have hf := hH.fits t _ ht'
    have g := hV u hu p b i hc t .tcb ht'
    simp only [HKind.bits] at hf g
    rcases g with g | g
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · unfold InObj at hin
    rcases hV u hu p b i hc q k hq with g | g
    · left; omega
    · right; omega

/-- **A step writing only cap-slot words** keeps the fact. -/
theorem UtZeroA.capw {Sg : Set U64} (hH : HeapOK H) {s s' : S} (h : UtZeroA st OS s)
    (hV : ValidUntypedA st H OS s) (hw : WritesIn st s s' (W7.CapW H.tcbs H.omega Sg))
    (hc : ∀ y ∈ OS, ∃ y0 ∈ OS, UB (capA st s' y) (capA st s y0)) : UtZeroA st OS s' :=
  h.writes hw (fun y0 hy0 p b i hcy w hw' => capw_off hH hV hy0 hcy hw') hc

/-- **`set_cap` of an `OS` slot with a cap `UB` the old one.** -/
theorem obj.Slot.set_cap.uz {Sg : Set U64} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega Sg OS) {s : S}
    (h : UtZeroA st OS s) (hV : ValidUntypedA st H OS s) {x : U64} (hx : x ∈ OS) {c : capability.Cap}
    (hwf : CapRt.EncWf c) (hb : UB c (capA st s x)) :
    obj.Slot.set_cap st x s c ⦃ s' => UtZeroA st OS s' ⦄ := by
  obtain ⟨w0, w1, he, hr⟩ := CapRt.decode_encode c hwf
  rw [set_cap_eq he, WP.spec_ok]
  have hw : WritesIn st s (L.wr (L.wr s x w0) (wa x 8#u64) w1) (W7.CapW H.tcbs H.omega Sg) :=
    ((writesIn_wr (hO.al0 hx)).trans (writesIn_wr (hO.al hx (k := 8#u64) (by simp) (by simp)))).mono
      fun b hb' => by
        rcases hb' with e | e
        · subst e; exact hO.cw0 hx
        · subst e; exact hO.cw hx (by simp) (by simp)
  refine h.capw hH hV hw fun y hy => ⟨y, hy, ?_⟩
  by_cases e : y = x
  · rw [e, capA_wr2_self hO hx hr]; exact hb
  · rw [capA_wr2_other hO hx hy e]; exact UB.refl _

/-! ## The `Tcb` arm of `create_object` -/

/-- The words `[t, t + 4096)` but the affinity word `t + 3520` and (gen 75) the `YIELD_TO` word `t + 3472`;
(gen 112) and the `IPC_BUFFER` word `t + 3512`. -/
def TFw (t : U64) (b : U64) : Prop :=
  InWin t 4096 b ∧ b.val ≠ t.val + 3520 ∧ b.val ≠ t.val + 3472 ∧ b.val ≠ t.val + 3512

theorem wr_tf {s : S} {t a v : U64} {o : Nat} (hal : t.val % 8 = 0) (ha : a.val = t.val + o) (ho : o < 4096)
    (h8 : o % 8 = 0) (hne : o ≠ 3520) (hne' : o ≠ 3472) (hne'' : o ≠ 3512) : WritesIn st s (L.wr s a v) (TFw t) :=
  (writesIn_wr (by show a.val % 8 = 0; rw [ha]; omega)).mono fun b e => by
    subst e; unfold TFw InWin; rw [ha]; omega

/-- (gen 138, Architect ruling R2 of 03:36Z) **`TFw` from offset 224**: the `Tcb` creation's register, domain and
name words lie above the seven cap slots, so a new TCB's slot words stay zero. -/
def TFwL (t : U64) (b : U64) : Prop := TFw t b ∧ t.val + 224 ≤ b.val

theorem wr_tfL {s : S} {t a v : U64} {o : Nat} (hal : t.val % 8 = 0) (ha : a.val = t.val + o) (ho : o < 4096)
    (h8 : o % 8 = 0) (hne : o ≠ 3520) (hne' : o ≠ 3472) (hne'' : o ≠ 3512) (hlo : 224 ≤ o) :
    WritesIn st s (L.wr s a v) (TFwL t) :=
  (writesIn_wr (by show a.val % 8 = 0; rw [ha]; omega)).mono fun b e => by
    subst e; unfold TFwL TFw InWin; rw [ha]; omega

/-- (gen 142) **`TFwL` at a `TcbInitK` offset** (QueueRetype's initialised TCB words): the `Tcb` creation's
register (`256 + 8 r`, `r < 37`), domain (`3432`) and name (from `3600`) words. -/
def TFwK (t : U64) (b : U64) : Prop := TFwL t b ∧ ∃ K, TcbInitK K ∧ b.val = t.val + K

theorem wr_tfK {s : S} {t a v : U64} {o : Nat} (hal : t.val % 8 = 0) (ha : a.val = t.val + o) (ho : o < 4096)
    (h8 : o % 8 = 0) (hne : o ≠ 3520) (hne' : o ≠ 3472) (hne'' : o ≠ 3512) (hlo : 224 ≤ o) (hK : TcbInitK o) :
    WritesIn st s (L.wr s a v) (TFwK t) :=
  (writesIn_wr (by show a.val % 8 = 0; rw [ha]; omega)).mono fun b e => by
    subst e; exact ⟨by unfold TFwL TFw InWin; rw [ha]; omega, o, hK, ha⟩

theorem set_reg_tfK {s : S} {t r v : U64} (hal : t.val % 8 = 0) (hf : t.val + 4096 ≤ 2 ^ 64) (hr : r.val < 37) :
    obj.Tcb.set_reg st t s r v ⦃ s' => WritesIn st s s' (TFwK t) ⦄ := by
  unfold obj.Tcb.set_reg
  simp only [lift, bind_ok]
  refine WP.spec_mono (LawfulStore.write_spec s _ v) fun s' e => ?_
  subst e
  have hv : (wa (wa t layout.tcb.REGS) (core.num.U64.wrapping_mul r 8#u64)).val = t.val + (256 + 8 * r.val) := by
    simp [layout.tcb.REGS, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def,
      U64.numBits]; omega
  exact wr_tfK hal hv (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ⟨Or.inl (by omega), by omega⟩

theorem set_reg_tfL {s : S} {t r v : U64} (hal : t.val % 8 = 0) (hf : t.val + 4096 ≤ 2 ^ 64) (hr : r.val < 37) :
    obj.Tcb.set_reg st t s r v ⦃ s' => WritesIn st s s' (TFwL t) ⦄ :=
  WP.spec_mono (set_reg_tfK hal hf hr) fun _ h => h.mono fun _ h => h.1

set_option maxHeartbeats 1000000 in
theorem init_context_tfK (s : S) {t : U64} (hal : t.val % 8 = 0) (hf : t.val + 4096 ≤ 2 ^ 64) :
    regs.init_context st s t ⦃ s' => WritesIn st s s' (TFwK t) ⦄ := by
  unfold regs.init_context regs.init_context_loop
  have hloop : loop (fun (s1, i1) => regs.init_context_loop.body st t s1 i1) (s, 0#u64) ⦃ s' =>
      WritesIn st s s' (TFwK t) ⦄ := by
    refine loop.spec_decr_nat (measure := fun x => 37 - x.2.val)
      (inv := fun x => x.2.val ≤ 37 ∧ WritesIn st s x.1 (TFwK t)) _ _ _ ?_ ⟨by simp, WritesIn.refl _ _⟩
    rintro ⟨s1, i⟩ ⟨hi, hw⟩
    unfold regs.init_context_loop.body
    simp only at hi hw ⊢
    by_cases hit : i < layout.reg.COUNT
    · rw [if_pos hit]
      have hit' : i.val < 37 := by have : i.val < layout.reg.COUNT.val := hit; simpa [layout.reg.COUNT] using this
      refine WP.spec_bind (set_reg_tfK (s := s1) (v := 0#u64) hal hf hit') fun s2 h2 => ?_
      obtain ⟨i1, h1e, h1v⟩ := spec_exA (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
      rw [h1e, bind_ok, WP.spec_ok]
      have h1 : i1.val = i.val + 1 := by simpa using h1v
      try dsimp only
      have H1 : i1.val ≤ 37 := by omega
      have H3 : 37 - i1.val < 37 - i.val := by omega
      first | exact ⟨⟨H1, hw.trans1 h2⟩, H3⟩ | exact ⟨H1, hw.trans1 h2, H3⟩
    · rw [if_neg hit, WP.spec_ok]; exact hw
  refine WP.spec_bind hloop fun s1 h1 => ?_
  refine WP.spec_bind (Pₘ := fun _ => True) (by unfold regs.PSTATE_USER; p0_split) fun v _ => ?_
  exact WP.spec_mono (set_reg_tfK (s := s1) (v := v) hal hf (by simp [layout.reg.SPSR_EL1])) fun s2 h2 =>
    h1.trans1 h2

theorem init_context_tfL (s : S) {t : U64} (hal : t.val % 8 = 0) (hf : t.val + 4096 ≤ 2 ^ 64) :
    regs.init_context st s t ⦃ s' => WritesIn st s s' (TFwL t) ⦄ :=
  WP.spec_mono (init_context_tfK s hal hf) fun _ h => h.mono fun _ h => h.1

theorem set_domain_tfK (s : S) {t v : U64} (hal : t.val % 8 = 0) (hf : t.val + 4096 ≤ 2 ^ 64) :
    obj.Tcb.set_domain st t s v ⦃ s' => WritesIn st s s' (TFwK t) ⦄ := by
  unfold obj.Tcb.set_domain
  rw [show layout.tcb.DOMAIN = ok 3432#u64 by unfold layout.tcb.DOMAIN layout.tcb.F; rfl]
  simp only [lift, bind_ok]
  refine WP.spec_mono (LawfulStore.write_spec s _ v) fun s' e => ?_
  subst e
  exact wr_tfK (o := 3432) hal (by simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ⟨Or.inr (Or.inl rfl), by omega⟩

theorem set_domain_tfL (s : S) {t v : U64} (hal : t.val % 8 = 0) (hf : t.val + 4096 ≤ 2 ^ 64) :
    obj.Tcb.set_domain st t s v ⦃ s' => WritesIn st s s' (TFwL t) ⦄ :=
  WP.spec_mono (set_domain_tfK s hal hf) fun _ h => h.mono fun _ h => h.1

set_option maxHeartbeats 1000000 in
theorem child_names_tfK (s : S) {child parent len : U64} (hal : child.val % 8 = 0)
    (hf : child.val + 4096 ≤ 2 ^ 64) :
    objects.set_child_name_loop1 st s child parent len 0#u64 ⦃ s' => WritesIn st s s' (TFwK child) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold objects.set_child_name_loop1
  refine loop.spec_decr_nat (measure := fun x => 8 - x.2.val)
    (inv := fun x => x.2.val ≤ 8 ∧ WritesIn st s x.1 (TFwK child)) _ _ _ ?_ ⟨by simp, WritesIn.refl _ _⟩
  rintro ⟨s1, w⟩ ⟨hw, hW⟩
  unfold objects.set_child_name_loop1.body
  simp only at hw hW ⊢
  by_cases h : w < 8#u64
  · rw [if_pos h]
    have h' : w.val < 8 := h
    obtain ⟨v, hv, -⟩ := spec_exA (P0.objects.set_child_name_loop1_loop0.p0 st s1 parent len w 0#u64 0#u64 hS)
    rw [hv, bind_ok]
    simp only [obj.Tcb.name_addr, lift, bind_ok]
    rw [show layout.tcb.NAME = ok 3600#u64 by unfold layout.tcb.NAME layout.tcb.F; rfl]
    simp only [bind_ok]
    refine WP.spec_bind (LawfulStore.write_spec s1 _ v) fun s2 e2 => ?_
    subst e2
    have hv' : (wa (wa child 3600#u64) (core.num.U64.wrapping_mul w 8#u64)).val = child.val + (3600 + 8 * w.val) := by
      simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
    have W2 := hW.trans1 (wr_tfK (s := s1) (v := v) hal hv' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (by omega)))), by omega⟩)
    obtain ⟨w1, h1e, h1v⟩ := spec_exA (U64.add_spec (x := w) (y := 1#u64) (by scalar_tac))
    rw [h1e, bind_ok, WP.spec_ok]
    have h1 : w1.val = w.val + 1 := by simpa using h1v
    try dsimp only
    have H1 : w1.val ≤ 8 := by omega
    have H3 : 8 - w1.val < 8 - w.val := by omega
    first | exact ⟨⟨H1, W2⟩, H3⟩ | exact ⟨H1, W2, H3⟩
  · rw [if_neg h, WP.spec_ok]; exact hW

theorem child_names_tfL (s : S) {child parent len : U64} (hal : child.val % 8 = 0)
    (hf : child.val + 4096 ≤ 2 ^ 64) :
    objects.set_child_name_loop1 st s child parent len 0#u64 ⦃ s' => WritesIn st s s' (TFwL child) ⦄ :=
  WP.spec_mono (child_names_tfK s hal hf) fun _ h => h.mono fun _ h => h.1

theorem set_child_name_tfK (s : S) {child parent : U64} (hal : child.val % 8 = 0)
    (hf : child.val + 4096 ≤ 2 ^ 64) :
    objects.set_child_name st s child parent ⦃ s' => WritesIn st s s' (TFwK child) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold objects.set_child_name
  simp only [fl4_abi.config.DEBUG_BUILD, ↓reduceIte, obj.Tcb.is_null, bind_ok]
  split
  · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
  · obtain ⟨len, hl, -⟩ := spec_exA (P0.objects.set_child_name_loop0.p0 st s parent 0#u64 hS)
    rw [hl, bind_ok]
    exact child_names_tfK s hal hf

theorem set_child_name_tfL (s : S) {child parent : U64} (hal : child.val % 8 = 0)
    (hf : child.val + 4096 ≤ 2 ^ 64) :
    objects.set_child_name st s child parent ⦃ s' => WritesIn st s s' (TFwL child) ⦄ :=
  WP.spec_mono (set_child_name_tfK s hal hf) fun _ h => h.mono fun _ h => h.1

theorem set_reg_tf {s : S} {t r v : U64} (hal : t.val % 8 = 0) (hf : t.val + 4096 ≤ 2 ^ 64) (hr : r.val < 37) :
    obj.Tcb.set_reg st t s r v ⦃ s' => WritesIn st s s' (TFw t) ⦄ :=
  WP.spec_mono (set_reg_tfL hal hf hr) fun _ h => h.mono fun _ h => h.1

theorem init_context_tf (s : S) {t : U64} (hal : t.val % 8 = 0) (hf : t.val + 4096 ≤ 2 ^ 64) :
    regs.init_context st s t ⦃ s' => WritesIn st s s' (TFw t) ⦄ :=
  WP.spec_mono (init_context_tfL s hal hf) fun _ h => h.mono fun _ h => h.1

theorem set_domain_tf (s : S) {t v : U64} (hal : t.val % 8 = 0) (hf : t.val + 4096 ≤ 2 ^ 64) :
    obj.Tcb.set_domain st t s v ⦃ s' => WritesIn st s s' (TFw t) ⦄ :=
  WP.spec_mono (set_domain_tfL s hal hf) fun _ h => h.mono fun _ h => h.1

theorem child_names_tf (s : S) {child parent len : U64} (hal : child.val % 8 = 0)
    (hf : child.val + 4096 ≤ 2 ^ 64) :
    objects.set_child_name_loop1 st s child parent len 0#u64 ⦃ s' => WritesIn st s s' (TFw child) ⦄ :=
  WP.spec_mono (child_names_tfL s hal hf) fun _ h => h.mono fun _ h => h.1

theorem set_child_name_tf (s : S) {child parent : U64} (hal : child.val % 8 = 0)
    (hf : child.val + 4096 ≤ 2 ^ 64) :
    objects.set_child_name st s child parent ⦃ s' => WritesIn st s s' (TFw child) ⦄ :=
  WP.spec_mono (set_child_name_tfL s hal hf) fun _ h => h.mono fun _ h => h.1

/-- Node 0's debug-list head word. -/
abbrev nwA (st : machine.Store S) [L : LawfulStore st] (s : S) : U64 := L.nodeAt s 0#u64 layout.node.DEBUG_TCBS

/-- The words a `Tcb` creation at `t` may write (module docstring). -/
def TcbWA (st : machine.Store S) [L : LawfulStore st] (s : S) (t b : U64) : Prop :=
  InWin t 4096 b ∨ b = nwA st s ∨ (L.mem s (nwA st s) ≠ 0#u64 ∧ b = dpA (L.mem s (nwA st s)))

/-- A debug-link word of an 8-aligned pointer is aligned (the wrap keeps the residue). -/
theorem dpA_al {h : U64} (hh : h.val % 8 = 0) : Aligned (dpA h) := by
  show _ % 8 = 0
  unfold dpA
  rw [wa_val, Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 2 ^ 64)]
  have : (3584#u64 : U64).val = 3584 := by simp
  omega

/-- (gen 75) **The words `debug_append` of `t` writes** with the affinity word 0: the new TCB's two debug links,
node 0's head word and the old head's `DEBUG_PREV`. -/
def DbgWA (st : machine.Store S) [L : LawfulStore st] (s : S) (t b : U64) : Prop :=
  b = dpA t ∨ b = dnA t ∨ b = nwA st s ∨ (L.mem s (nwA st s) ≠ 0#u64 ∧ b = dpA (L.mem s (nwA st s)))

/-- (gen 75) The old head's `DEBUG_PREV` word lies off the new TCB and off the head word. -/
def DbgSep (st : machine.Store S) [L : LawfulStore st] (s : S) (t : U64) : Prop :=
  L.mem s (nwA st s) ≠ 0#u64 → ¬ InWin t 4096 (dpA (L.mem s (nwA st s))) ∧ dpA (L.mem s (nwA st s)) ≠ nwA st s

set_option maxHeartbeats 1000000 in
/-- (gen 75) **`debug_append` with the affinity word 0, its words and values**: it writes `DbgWA`, leaves `t` in
node 0's head word and, when the old head's `DEBUG_PREV` word is apart (`DbgSep`, the head word off `t`), links `t`
in front of the old head `h` (`debug_next t = h`, `debug_prev t = 0`, `debug_prev h = t`). -/
theorem debug_append_v (s : S) {t : U64} (hal : t.val % 8 = 0) (hf : t.val + 4096 ≤ 2 ^ 64)
    (haf : L.mem s (affA t) = 0#u64) (hnA : Aligned (nwA st s))
    (hhd : L.mem s (nwA st s) ≠ 0#u64 → (L.mem s (nwA st s)).val % 8 = 0) :
    objects.debug_append st s t ⦃ s' => WritesIn st s s' (DbgWA st s t) ∧ L.mem s' (nwA st s) = t ∧
      (DbgSep st s t → ¬ InWin t 4096 (nwA st s) → L.mem s' (dnA t) = L.mem s (nwA st s) ∧
        L.mem s' (dpA t) = 0#u64 ∧ (L.mem s (nwA st s) ≠ 0#u64 → L.mem s' (dpA (L.mem s (nwA st s))) = t)) ⦄ := by
  unfold objects.debug_append
  refine WP.spec_bind (obj.Tcb.affinity.spec s t) fun cpu ecpu => ?_
  rw [haf] at ecpu; subst ecpu
  refine WP.spec_bind (obj.node_get.spec s 0#u64 _) fun hd ehd => ?_
  subst ehd
  refine WP.spec_bind (obj.Tcb.set_debug_prev.wr s t 0#u64) fun s1 e1 => ?_
  subst e1
  refine WP.spec_bind (obj.Tcb.set_debug_next.wr _ t _) fun s2 e2 => ?_
  subst e2
  have hdp : (dpA t).val = t.val + 3584 := by
    unfold dpA; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hdn : (dnA t).val = t.val + 3576 := by
    unfold dnA; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have adp : Aligned (dpA t) := by show _ % 8 = 0; rw [hdp]; omega
  have adn : Aligned (dnA t) := by show _ % 8 = 0; rw [hdn]; omega
  have hpn : dpA t ≠ dnA t := fun e => by have := congrArg UScalar.val e; omega
  have w1 : WritesIn st s (L.wr s (dpA t) 0#u64) (DbgWA st s t) :=
    (writesIn_wr adp).mono fun b e => Or.inl e
  have w2 := w1.trans1 ((writesIn_wr (s := L.wr s (dpA t) 0#u64) (v := L.mem s (nwA st s)) adn).mono
    fun b e => Or.inr (Or.inl e))
  set s2 := L.wr (L.wr s (dpA t) 0#u64) (dnA t) (L.mem s (nwA st s)) with hs2
  have v2n : L.mem s2 (dnA t) = L.mem s (nwA st s) := by rw [hs2, L.mem_wr _ _ _ _ adn adn, if_pos rfl]
  have v2p : L.mem s2 (dpA t) = 0#u64 := by
    rw [hs2, L.mem_wr _ _ _ _ adn adp, if_neg (Ne.symm hpn), L.mem_wr _ _ _ _ adp adp, if_pos rfl]
  refine WP.spec_bind (Pₘ := fun r : S × U64 => r.2 = t ∧ WritesIn st s r.1 (DbgWA st s t) ∧
      WritesIn st s2 r.1 (fun b => L.mem s (nwA st s) ≠ 0#u64 ∧ b = dpA (L.mem s (nwA st s))) ∧
      (L.mem s (nwA st s) ≠ 0#u64 → L.mem r.1 (dpA (L.mem s (nwA st s))) = t)) ?_ ?_
  · split
    · rename_i hn
      have hn' : L.mem s (nwA st s) ≠ 0#u64 := by simpa using hn
      refine WP.spec_bind (obj.Tcb.set_debug_prev.wr _ _ t) fun s3 e3 => ?_
      subst e3
      have ha : Aligned (dpA (L.mem s (nwA st s))) := dpA_al (hhd hn')
      exact (WP.spec_ok _).2 ⟨rfl, w2.trans1 ((writesIn_wr ha).mono fun b e => Or.inr (Or.inr (Or.inr ⟨hn', e⟩))),
        (writesIn_wr ha).mono fun b e => ⟨hn', e⟩, fun _ => by rw [L.mem_wr _ _ _ _ ha ha, if_pos rfl]⟩
    · rename_i hn
      have hn' : L.mem s (nwA st s) = 0#u64 := by
        by_contra h
        exact hn (by simpa using h)
      exact (WP.spec_ok _).2 ⟨rfl, w2, WritesIn.refl _ _, fun h => absurd hn' h⟩
  rintro ⟨s3, t1⟩ ⟨e, w3, w3', v3⟩
  simp only at e w3 w3' v3
  subst t1
  try simp only [WP.uncurry'_pair]
  refine WP.spec_mono (obj.node_set.spec s3 0#u64 _ _) fun s4 e4 => ?_
  subst e4
  have hn3 : L.nodeAt s3 0#u64 layout.node.DEBUG_TCBS = nwA st s := nodeAt_of_ksb w3.1 _ _
  rw [hn3]
  have w4 := writesIn_wr (st := st) (s := s3) (v := t) hnA
  refine ⟨w3.trans1 (w4.mono fun b e => Or.inr (Or.inr (Or.inl e))), by rw [L.mem_wr _ _ _ _ hnA hnA, if_pos rfl],
    fun hsep hnW => ?_⟩
  have nW : ∀ b : U64, InWin t 4096 b → ¬ b = nwA st s := fun b hb e => hnW (e ▸ hb)
  have iwn : InWin t 4096 (dnA t) := by unfold InWin; rw [hdn]; omega
  have iwp : InWin t 4096 (dpA t) := by unfold InWin; rw [hdp]; omega
  have off3 : ∀ b : U64, Aligned b → InWin t 4096 b → L.mem s3 b = L.mem s2 b := fun b hb hw =>
    w3'.mem_eq hb fun ⟨hn, e⟩ => (hsep hn).1 (e ▸ hw)
  refine ⟨?_, ?_, fun hn => ?_⟩
  · rw [w4.mem_eq adn (nW _ iwn), off3 _ adn iwn, v2n]
  · rw [w4.mem_eq adp (nW _ iwp), off3 _ adp iwp, v2p]
  · rw [w4.mem_eq (dpA_al (hhd hn)) (hsep hn).2, v3 hn]

/-- **`debug_append` with the affinity word 0** (module docstring; x86 `debug_append_frame`); (gen 75) from
`debug_append_v`. -/
theorem debug_append_fz (s : S) {t : U64} (hal : t.val % 8 = 0) (hf : t.val + 4096 ≤ 2 ^ 64)
    (haf : L.mem s (affA t) = 0#u64) (hnA : Aligned (nwA st s))
    (hhd : L.mem s (nwA st s) ≠ 0#u64 → (L.mem s (nwA st s)).val % 8 = 0) :
    objects.debug_append st s t ⦃ s' => WritesIn st s s' (TcbWA st s t) ∧ L.mem s' (nwA st s) = t ⦄ := by
  have hdp : (dpA t).val = t.val + 3584 := by
    unfold dpA; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hdn : (dnA t).val = t.val + 3576 := by
    unfold dnA; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  refine WP.spec_mono (debug_append_v s hal hf haf hnA hhd) fun s' ⟨w, h, _⟩ => ⟨w.mono fun b hb => ?_, h⟩
  rcases hb with e | e | e | e
  · left; unfold InWin; rw [e, hdp]; omega
  · left; unfold InWin; rw [e, hdn]; omega
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)

section arch
variable {A : Type _} {ar : machine.Arch A}

/-- (gen 142) **The words a `Tcb` creation at `t` may write, exactly**: its `TcbInitK` words (`TFwK`, and the two
debug links at `3576` / `3584`), node 0's head word and the old head's `DEBUG_PREV`. -/
def TcbKA (st : machine.Store S) [L : LawfulStore st] (s : S) (t b : U64) : Prop :=
  (∃ K, TcbInitK K ∧ b.val = t.val + K) ∨ b = nwA st s ∨ (L.mem s (nwA st s) ≠ 0#u64 ∧ b = dpA (L.mem s (nwA st s)))

set_option maxHeartbeats 2000000 in
/-- (gen 142) **`tcbVL` with the exact write frame** `TcbKA` (`tcbVL`'s body, moved, over the `TFwK` lemmas): what
QueueRetype's `WinInit` reads of a new TCB; `tcbVL` is its projection. -/
theorem create_object.tcbVK (s : S) (a : A) (nt b0 us : U64) (dev : Bool) (hn : nt.val = 1)
    (hal : b0.val % 8 = 0) (hf : b0.val + 4096 ≤ 2 ^ 64) (haf : L.mem s (affA b0) = 0#u64)
    (hnA : Aligned (nwA st s)) (hnW : ¬ InWin b0 4096 (nwA st s))
    (hhd : L.mem s (nwA st s) ≠ 0#u64 → (L.mem s (nwA st s)).val % 8 = 0) :
    objects.create_object st ar s a nt b0 us dev ⦃ r => (r.1 = newCapA nt.val b0 us dev ∧
      WritesIn st s r.2.1 (TcbWA st s b0) ∧ L.mem r.2.1 (nwA st s) = b0 ∧
      (DbgSep st s b0 → L.mem r.2.1 (dnA b0) = L.mem s (nwA st s) ∧ L.mem r.2.1 (dpA b0) = 0#u64 ∧
        (L.mem s (nwA st s) ≠ 0#u64 → L.mem r.2.1 (dpA (L.mem s (nwA st s))) = b0) ∧
        L.mem r.2.1 (yieldA b0) = L.mem s (yieldA b0) ∧ L.mem r.2.1 (affA b0) = 0#u64 ∧
        L.mem r.2.1 (wa b0 3512#u64) = L.mem s (wa b0 3512#u64) ∧
        ∀ K : U64, K.val < 224 → K.val % 8 = 0 → L.mem r.2.1 (wa b0 K) = L.mem s (wa b0 K))) ∧
      WritesIn st s r.2.1 (TcbKA st s b0) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  obtain rfl : nt = 1#u64 := UScalar.eq_of_val_eq (by simp [hn])
  have hcap : newCapA (1#u64 : U64).val b0 us dev = .Thread b0 := by first | rfl | simp [newCapA]
  rw [hcap]
  unfold objects.create_object
  simp (config := { decide := true }) only [fl4_abi.consts.object.Tcb, ↓reduceIte, ite_true]
  refine WP.spec_bind (init_context_tfK s hal hf) fun s1 f1 => ?_
  unfold objects.init_fpu debug.init_context
  simp only [bind_ok]
  refine WP.spec_bind (sched.cur_domain.spec' s1) fun d _ => ?_
  refine WP.spec_bind (set_domain_tfK s1 (v := d) hal hf) fun s4 f4 => ?_
  refine WP.spec_bind (sched.cur_thread.spec s4) fun ct _ => ?_
  refine WP.spec_bind (set_child_name_tfK s4 (parent := ct) hal hf) fun s5 f5 => ?_
  have fK := (f1.trans1 f4).trans1 f5
  have fL := fK.mono fun _ h => h.1
  have f := fL.mono fun _ h => h.1
  have hk : L.ksb s5 = L.ksb s := f.1
  have hnw : nwA st s5 = nwA st s := nodeAt_of_ksb hk _ _
  have hav : (affA b0).val = b0.val + 3520 := by
    unfold affA; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have haA : Aligned (affA b0) := by show _ % 8 = 0; rw [hav]; omega
  have haf5 : L.mem s5 (affA b0) = 0#u64 := by
    have hnT : ¬ TFw b0 (affA b0) := fun h => h.2.1 hav
    rw [f.mem_eq haA hnT]; exact haf
  have hhv : L.mem s5 (nwA st s5) = L.mem s (nwA st s) := by
    rw [hnw]; exact f.mem_eq hnA fun h => hnW h.1
  have hyv : (yieldA b0).val = b0.val + 3472 := by
    unfold yieldA; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hdp : (dpA b0).val = b0.val + 3584 := by
    unfold dpA; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hdn : (dnA b0).val = b0.val + 3576 := by
    unfold dnA; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hyA : Aligned (yieldA b0) := by show _ % 8 = 0; rw [hyv]; omega
  have hyW : InWin b0 4096 (yieldA b0) := by unfold InWin; rw [hyv]; omega
  refine WP.spec_bind (debug_append_v s5 hal hf haf5 (by rw [hnw]; exact hnA) (by rw [hhv]; exact hhd))
    fun s6 ⟨f6, h6, v6⟩ => ?_
  refine (WP.spec_ok _).2 ⟨⟨rfl, ?_, by rw [← hnw]; exact h6, fun hsep => ?_⟩, ?_⟩
  · refine (f.mono fun b h => Or.inl h.1).trans1 (f6.mono fun b h => ?_)
    unfold DbgWA at h
    rw [hhv, hnw] at h
    rcases h with e | e | e | e
    · left; unfold InWin; rw [e, hdp]; omega
    · left; unfold InWin; rw [e, hdn]; omega
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  · have hsep5 : DbgSep st s5 b0 := by unfold DbgSep; rw [hhv, hnw]; exact hsep
    obtain ⟨e1, e2, e3⟩ := v6 hsep5 (by rw [hnw]; exact hnW)
    rw [hhv] at e1 e3
    have k6 : L.mem s6 (yieldA b0) = L.mem s5 (yieldA b0) := f6.mem_eq hyA fun h => by
      unfold DbgWA at h
      rw [hhv, hnw] at h
      rcases h with e | e | e | ⟨h0, e⟩
      · have := congrArg UScalar.val e; omega
      · have := congrArg UScalar.val e; omega
      · exact hnW (e ▸ hyW)
      · exact (hsep h0).1 (e ▸ hyW)
    have haW : InWin b0 4096 (affA b0) := by unfold InWin; rw [hav]; omega
    have k7 : L.mem s6 (affA b0) = L.mem s5 (affA b0) := f6.mem_eq haA fun h => by
      unfold DbgWA at h
      rw [hhv, hnw] at h
      rcases h with e | e | e | ⟨h0, e⟩
      · have := congrArg UScalar.val e; omega
      · have := congrArg UScalar.val e; omega
      · exact hnW (e ▸ haW)
      · exact (hsep h0).1 (e ▸ haW)
    have hiv : (wa b0 3512#u64).val = b0.val + 3512 := by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    have hiA : Aligned (wa b0 3512#u64) := by show _ % 8 = 0; rw [hiv]; omega
    have hiW : InWin b0 4096 (wa b0 3512#u64) := by unfold InWin; rw [hiv]; omega
    have k8 : L.mem s6 (wa b0 3512#u64) = L.mem s5 (wa b0 3512#u64) := f6.mem_eq hiA fun h => by
      unfold DbgWA at h
      rw [hhv, hnw] at h
      rcases h with e | e | e | ⟨h0, e⟩
      · have := congrArg UScalar.val e; omega
      · have := congrArg UScalar.val e; omega
      · exact hnW (e ▸ hiW)
      · exact (hsep h0).1 (e ▸ hiW)
    have kLo : ∀ K : U64, K.val < 224 → K.val % 8 = 0 → L.mem s6 (wa b0 K) = L.mem s (wa b0 K) := fun K hK hK8 => by
      have hkv : (wa b0 K).val = b0.val + K.val := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      have hkA : Aligned (wa b0 K) := by show _ % 8 = 0; rw [hkv]; omega
      have hkW : InWin b0 4096 (wa b0 K) := by unfold InWin; rw [hkv]; omega
      refine (f6.mem_eq hkA fun h => ?_).trans (fL.mem_eq hkA fun h => absurd h.2 (by rw [hkv]; omega))
      unfold DbgWA at h
      rw [hhv, hnw] at h
      rcases h with e | e | e | ⟨h0, e⟩
      · have := congrArg UScalar.val e; rw [hkv, hdp] at this; omega
      · have := congrArg UScalar.val e; rw [hkv, hdn] at this; omega
      · exact hnW (e ▸ hkW)
      · exact (hsep h0).1 (e ▸ hkW)
    exact ⟨e1, e2, e3, k6.trans (f.mem_eq hyA fun h => h.2.2.1 hyv), k7.trans haf5,
      k8.trans (f.mem_eq hiA fun h => h.2.2.2 hiv), kLo⟩
  · refine (fK.mono fun b h => Or.inl h.2).trans1 (f6.mono fun b h => ?_)
    unfold DbgWA at h
    rw [hhv, hnw] at h
    rcases h with e | e | e | e
    · exact Or.inl ⟨3584, ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by norm_num⟩, by rw [e, hdp]⟩
    · exact Or.inl ⟨3576, ⟨Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩, by rw [e, hdn]⟩
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)

/-- (gen 138) **`tcbV` with the seven cap slots kept** (R2): `tcbV`'s post and, under `DbgSep`, every word below
offset 224 kept (`TFwL`; `debug_append`'s words lie above it or off the window). (gen 75) **`create_object` of a `Tcb`, with the debug-link values**: `tcbW`'s post and, when the old head's
`DEBUG_PREV` word is apart (`DbgSep`), the new TCB's links (`debug_next` the old head, `debug_prev` null), the old
head's `debug_prev` the new TCB, and the new TCB's `YIELD_TO` word kept (off `TFw` and off `debug_append`'s words);
(gen 77) its affinity word 0 (off `TFw` and off `debug_append`'s words). -/
theorem create_object.tcbVL (s : S) (a : A) (nt b0 us : U64) (dev : Bool) (hn : nt.val = 1)
    (hal : b0.val % 8 = 0) (hf : b0.val + 4096 ≤ 2 ^ 64) (haf : L.mem s (affA b0) = 0#u64)
    (hnA : Aligned (nwA st s)) (hnW : ¬ InWin b0 4096 (nwA st s))
    (hhd : L.mem s (nwA st s) ≠ 0#u64 → (L.mem s (nwA st s)).val % 8 = 0) :
    objects.create_object st ar s a nt b0 us dev ⦃ r => r.1 = newCapA nt.val b0 us dev ∧
      WritesIn st s r.2.1 (TcbWA st s b0) ∧ L.mem r.2.1 (nwA st s) = b0 ∧
      (DbgSep st s b0 → L.mem r.2.1 (dnA b0) = L.mem s (nwA st s) ∧ L.mem r.2.1 (dpA b0) = 0#u64 ∧
        (L.mem s (nwA st s) ≠ 0#u64 → L.mem r.2.1 (dpA (L.mem s (nwA st s))) = b0) ∧
        L.mem r.2.1 (yieldA b0) = L.mem s (yieldA b0) ∧ L.mem r.2.1 (affA b0) = 0#u64 ∧
        L.mem r.2.1 (wa b0 3512#u64) = L.mem s (wa b0 3512#u64) ∧
        ∀ K : U64, K.val < 224 → K.val % 8 = 0 → L.mem r.2.1 (wa b0 K) = L.mem s (wa b0 K)) ⦄ :=
  WP.spec_mono (create_object.tcbVK s a nt b0 us dev hn hal hf haf hnA hnW hhd) fun _ h => h.1


/-- (gen 75) **`create_object` of a `Tcb`, with the debug-link values**: `tcbW`'s post and, when the old head's
`DEBUG_PREV` word is apart (`DbgSep`), the new TCB's links (`debug_next` the old head, `debug_prev` null), the old
head's `debug_prev` the new TCB, and the new TCB's `YIELD_TO` word kept (off `TFw` and off `debug_append`'s words);
(gen 77) its affinity word 0 (off `TFw` and off `debug_append`'s words). -/
theorem create_object.tcbV (s : S) (a : A) (nt b0 us : U64) (dev : Bool) (hn : nt.val = 1)
    (hal : b0.val % 8 = 0) (hf : b0.val + 4096 ≤ 2 ^ 64) (haf : L.mem s (affA b0) = 0#u64)
    (hnA : Aligned (nwA st s)) (hnW : ¬ InWin b0 4096 (nwA st s))
    (hhd : L.mem s (nwA st s) ≠ 0#u64 → (L.mem s (nwA st s)).val % 8 = 0) :
    objects.create_object st ar s a nt b0 us dev ⦃ r => r.1 = newCapA nt.val b0 us dev ∧
      WritesIn st s r.2.1 (TcbWA st s b0) ∧ L.mem r.2.1 (nwA st s) = b0 ∧
      (DbgSep st s b0 → L.mem r.2.1 (dnA b0) = L.mem s (nwA st s) ∧ L.mem r.2.1 (dpA b0) = 0#u64 ∧
        (L.mem s (nwA st s) ≠ 0#u64 → L.mem r.2.1 (dpA (L.mem s (nwA st s))) = b0) ∧
        L.mem r.2.1 (yieldA b0) = L.mem s (yieldA b0) ∧ L.mem r.2.1 (affA b0) = 0#u64 ∧
        L.mem r.2.1 (wa b0 3512#u64) = L.mem s (wa b0 3512#u64)) ⦄ :=
  WP.spec_mono (create_object.tcbVL s a nt b0 us dev hn hal hf haf hnA hnW hhd) fun _ ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, fun hs => let ⟨e1, e2, e3, e4, e5, e6, _⟩ := h4 hs; ⟨e1, e2, e3, e4, e5, e6⟩⟩

/-- **`create_object` of a `Tcb`** (module docstring; x86 `create_tcb_frame`); (gen 75) from `tcbV`. -/
theorem create_object.tcbW (s : S) (a : A) (nt b0 us : U64) (dev : Bool) (hn : nt.val = 1)
    (hal : b0.val % 8 = 0) (hf : b0.val + 4096 ≤ 2 ^ 64) (haf : L.mem s (affA b0) = 0#u64)
    (hnA : Aligned (nwA st s)) (hnW : ¬ InWin b0 4096 (nwA st s))
    (hhd : L.mem s (nwA st s) ≠ 0#u64 → (L.mem s (nwA st s)).val % 8 = 0) :
    objects.create_object st ar s a nt b0 us dev ⦃ r => r.1 = newCapA nt.val b0 us dev ∧
      WritesIn st s r.2.1 (TcbWA st s b0) ∧ L.mem r.2.1 (nwA st s) = b0 ⦄ :=
  WP.spec_mono (create_object.tcbV s a nt b0 us dev hn hal hf haf hnA hnW hhd) fun _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩

end arch

end ST
end R
end W7

end

end Fl4ProofsA64.P1
