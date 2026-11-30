/-
P1 (aarch64, gen 136): **`PoolObj` across `untyped::decode`** (Architect ruling of gen 136, item 2: retype with a
creation frame excluding the ASID-table words, and the reset; crates/fl4-core/src/untyped.rs).

* **The ASID-table words are not written** (`untyped.decode.tabK`: the decode writes only words outside `AsW kb`).
  MdbUZR's creation frame `RFw … Sg …` contains `CapW … H.omega Sg`, and the table words are `H.omega \ H.frame`
  words (`VrOK.om` / `sg`), so the frame is taken at `Sg' = H.frame ∪ AsW kb`: **`CrtP.widen`** (the creation's start
  record at a larger `Sg`: the `OS` slot words are no table words, `VrOK.os`), then MdbLiveU's `liveR` / `liveD`
  give `RFw … Sg' …`. **`TabF`** (from `VrOK` and the scheduler invariant: a table word lies outside every TCB and
  node, `SchedQueuesInvX.omega`, in no `OS` slot, off the low globals) rules out each frame word:
  **`TabF.notRFw`** (TCB low words and debug links, node 0's debug head, the new objects inside the RAM source's
  region, off the block by `KsOffA`), **`TabF.rst`** (the reset's region, slot words and preemption-point words),
  and the restart write (the current thread's `STATE`, the core's `SCHED_ACTION`). The no-reset creation start is
  MdbLiveU's `CrtP.of0` (gen 136, moved out of `live0I`).
* **Pool objects are kept** (`untyped.decode.poolObj`, over MdbLiveU's `sysLZ`): a nonzero entry's pool is named
  by an `AsidPool` cap (`PoolNamed`); kept heap objects survive the growth; at a RAM reset (the only end whose kept
  heap is not the decode's, `sysLZ`'s provenance) the childless source (`ensure_no_children.noKey`) has no
  `AsidPool` cap pointing into its region, so the pool object is not dropped.
* (ruling of 03:05Z) **`KsFoot`** (an exact arm footprint: non-`other` objects, `OS` slots, the block below the
  table, `Ub`, regions off the block), **`asW_not_ksFoot`** (from the two-region `HeapKsOff`, `SlotKs`, `KsU`),
  **`WritesIn.asW`**: the generic helper for arms exporting an exact footprint; `untyped.decode.tabK` is the explicit
  exclusion for a coarse `H.omega` frame.
* Tops **`untyped.decode.poolObj`**, **`syscall.decode_invocation.untyped_poolObj`**: `SysL` and
  `PoolObj st H s0 → PoolObj st H' s'` over the same `H'`.

Named premises: none new (MdbSysZ's [P] `A64FrameMasks`, as `untyped.decode.s1a`). Case facts: S1aPlace's
`PoolObj` (ruled gen 132), MdbPoolN's `PoolNamed`.
-/
import Fl4ProofsA64.P1.S1aKsGlob
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-- **What the decode's start says of the ASID-table words** (module docstring). -/
structure TabF (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (s0 : S) : Prop where
  ksw : (L.ksb s0).val + 788736 ≤ 2 ^ 64
  out : ∀ b, AsW (L.ksb s0) b → OutsideObjs st H.tcbs Cs s0 b
  os : ∀ b, AsW (L.ksb s0) b → ¬ InOS OS b
  ks : ∀ b, AsW (L.ksb s0) b → ∀ o : U64, o.val < 223488 → wa (L.ksb s0) o ≠ b
  cur : L.cpu s0 ∈ Cs
  ncur : NodePlaced st H.tcbs s0 (L.cpu s0)
  c0 : 0#u64 ∈ Cs
  n0 : NodePlaced st H.tcbs s0 0#u64

theorem TabF.of {Sg Scs Vc Ub Pt X : Set U64} {Z : U64 → Nat} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    {s0 : S} (hvr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq) (hkw : (L.ksb s0).val + 788736 ≤ 2 ^ 64)
    (h0 : 0#u64 ∈ Cs) : TabF st H Cs OS s0 :=
  ⟨hkw, fun b h => q.omega b (hvr.om b (Or.inr h)), fun b h => hvr.os b (Or.inr h),
    fun b h => hvr.ks b (Or.inr h), q.cur, q.nodes _ q.cur, h0, q.nodes _ h0⟩

section facts
variable {s0 : S} (F : TabF st H Cs OS s0)
include F

/-- A table word is no word of a heap TCB. -/
theorem TabF.tcb (hH : HeapOK H) {t : U64} (ht : H t = some .tcb) {K : U64} (hK : K.val < 4096) {b : U64}
    (hb : AsW (L.ksb s0) b) : wa t K ≠ b := by
  intro e
  have hf := hH.fits t _ ht
  simp only [HKind.bits, Nat.reducePow] at hf
  have hv : (wa t K).val = t.val + K.val := wadd_val (by omega)
  have e12 : (2 : Nat) ^ 12 = 4096 := by norm_num
  have g := (F.out b hb).2.1 t ht
  rw [← e, hv] at g
  rw [e12] at g
  omega

/-- A table word is no word of a node of `Cs`. -/
theorem TabF.node {s : S} (hk : L.ksb s = L.ksb s0) {c : U64} (hc : c ∈ Cs) (hN : NodePlaced st H.tcbs s0 c)
    {off : U64} (ho : off.val < 4288) {b : U64} (hb : AsW (L.ksb s0) b) : L.nodeAt s c off ≠ b := by
  intro e
  rw [nodeAt_of_ksb hk] at e
  have hv := nodeAt_val hN ho
  have g := (F.out b hb).2.2 c hc
  rw [← e, hv] at g
  omega

/-- A table word is off a region off the state block. -/
theorem TabF.reg {lo hi : Nat} (hR : (L.ksb s0).val + 788736 ≤ lo ∨ hi ≤ (L.ksb s0).val) {b : U64}
    (hb : AsW (L.ksb s0) b) : ¬ (lo ≤ b.val ∧ b.val < hi) := by
  obtain ⟨o, h1, h2, -, rfl⟩ := hb
  have hv : (wa (L.ksb s0) o).val = (L.ksb s0).val + o.val := wadd_val (by have := F.ksw; omega)
  rw [hv]
  omega

/-- **No word of the creation frame at `Sg' = H.frame ∪ AsW` is a table word** (module docstring). -/
theorem TabF.notRFw (hH : HeapOK H) {H1 : Heap} (hsub : ∀ t, H1 t = some .tcb → H t = some .tcb) {s1 : S}
    (hk1 : L.ksb s1 = L.ksb s0) {wk : Prop} {base z : U64} {j : Nat}
    (hwin : ∀ b, AsW (L.ksb s0) b → wk → ¬ (base.val ≤ b.val ∧ b.val < base.val + j * 2 ^ z.val)) {b : U64}
    (hb : AsW (L.ksb s0) b) : ¬ RFw st H1 (H.frame ∪ {b | AsW (L.ksb s0) b}) s1 wk base z j b := by
  rintro (hc | ⟨hw, h1, h2⟩ | e | ⟨t, ht, e⟩)
  · rcases hc with ⟨t, ht, K, hK, e⟩ | ⟨-, hn⟩
    · exact F.tcb hH (hsub t ht) (K := K) (by omega) hb e.symm
    · exact hn (Set.mem_union_right _ hb)
  · exact hwin b hb hw ⟨h1, h2⟩
  · exact F.node hk1 F.c0 F.n0 (off := layout.node.DEBUG_TCBS) (by simp) hb e.symm
  · exact F.tcb hH (hsub t ht) (K := 3584#u64) (by simp) hb e.symm

/-- A table word is neither of a slot's first two words. -/
theorem TabF.slotw {x : U64} (hx : x ∈ OS) (hfit : x.val + 32 ≤ 2 ^ 64) {b : U64} (hb : AsW (L.ksb s0) b) :
    ¬ (b = x ∨ b = wa x 8#u64) := by
  rintro (e | e)
  · exact F.os x (e ▸ hb) ⟨x, hx, le_refl _, by omega⟩
  · have h8 : (wa x 8#u64).val = x.val + 8 := by rw [wv hfit (by simp)]; simp
    exact F.os (wa x 8#u64) (e ▸ hb) ⟨x, hx, by omega, by omega⟩

/-- **No word of the reset (`RstW`) is a table word** (module docstring). -/
theorem TabF.rst {s2 : S} (hk : L.ksb s2 = L.ksb s0) (hc : L.cpu s2 = L.cpu s0) {x p sb : U64}
    (hR : (L.ksb s0).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s0).val) (hx : x ∈ OS)
    (hfit : x.val + 32 ≤ 2 ^ 64) {b : U64} (hb : AsW (L.ksb s0) b) : ¬ RstW st s2 x p sb b := by
  rintro (h | h | h)
  · exact F.reg hR hb h
  · exact F.slotw hx hfit hb h
  · rcases PPW.of hk hc h with e | e | e
    · exact F.ks _ hb _ (by simp) e.symm
    · unfold LawfulStore.nodeA at e
      exact F.node rfl F.cur F.ncur (by simp) hb e.symm
    · unfold LawfulStore.nodeA at e
      exact F.node rfl F.cur F.ncur (by simp) hb e.symm

end facts

/-- **The creation's start record at a larger `Sg`** (module docstring): the slot words stay off the added set. -/
theorem CrtP.widen {H1 : Heap} {Sg X OS1 : Set U64} {s1 : S} {slot p sb fi1 aligned nt us dest off win : U64}
    {dev : Bool} (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 dev aligned nt us dest off win)
    (hX : ∀ x ∈ OS1, ∀ o : U64, o.val < 32 → o.val % 8 = 0 → wa x o ∉ X) :
    CrtP st H1 Cs (Sg ∪ X) OS1 s1 slot p sb fi1 dev aligned nt us dest off win :=
  { C with
    os := ⟨fun x hx => ⟨(C.os.slot x hx).1, fun o ho h8 => Or.imp id (fun h =>
      ⟨h.1, fun h' => Or.elim ((Set.mem_union _ _ _).1 h') h.2 (hX x hx o ho h8)⟩) ((C.os.slot x hx).2 o ho h8)⟩,
      C.os.fit, C.os.disj, C.os.nz⟩
    nc := fun h => C.nc (Or.imp id (fun h => ⟨h.1, fun h' => h.2 (Set.mem_union_left _ h')⟩) h) }


/-! ## (gen 136, ruling of 03:05Z) The `AsW` exclusion for exact arm footprints -/

/-- **An exact arm footprint word** (ruling of 03:05Z): a word of a non-`other` heap object, an `OS` slot word, a
state-block word below the ASID table (`kb + o`, `o < 772352`: the globals and the 128 per-core nodes), a `Ub`
word, or a word of a region off the state block (an untyped free / reset range, MdbUZD's `KsOffA`). -/
def KsFoot (H : Heap) (OS Ub : Set U64) (kb b : U64) : Prop :=
  (∃ q k, H q = some k ∧ (∀ z, k ≠ .other z) ∧ q.val ≤ b.val ∧ b.val < q.val + 2 ^ k.bits) ∨ InOS OS b ∨
    (∃ o : U64, o.val < 772352 ∧ b = wa kb o) ∨ b ∈ Ub ∨
    (∃ lo hi : Nat, (kb.val + 788736 ≤ lo ∨ hi ≤ kb.val) ∧ lo ≤ b.val ∧ b.val < hi)

/-- **No ASID-table word is an exact footprint word** (ruling of 03:05Z: from the two-region `HeapKsOff`, `SlotKs`,
`KsU` and the block's region placement). -/
theorem asW_not_ksFoot {OS Ub : Set U64} {kb b : U64} (hks : HeapKsOff H kb) (hS : SlotKs OS kb) (hU : KsU Ub kb)
    (hkw : kb.val + 788736 ≤ 2 ^ 64) (hb : AsW kb b) : ¬ KsFoot H OS Ub kb b := by
  obtain ⟨o, h1, h2, -, rfl⟩ := hb
  have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
  rintro (⟨q, k, hq, hk, g1, g2⟩ | ⟨y, hy, g1, g2⟩ | ⟨o', ho', e⟩ | hu | ⟨lo, hi, hR, g1, g2⟩)
  · rw [hv] at g1 g2; rcases hks.1 q k hq hk with g | g <;> omega
  · rw [hv] at g1 g2; rcases (hS y hy).2 with g | g <;> omega
  · have hv' : (wa kb o').val = kb.val + o'.val := wadd_val (by omega)
    have := congrArg UScalar.val e
    rw [hv, hv'] at this; omega
  · have := hU _ hu; rw [hv] at this; omega
  · rw [hv] at g1 g2; omega

/-- **A step writing only exact footprint words keeps every ASID-table word** (ruling of 03:05Z). -/
theorem WritesIn.asW {s s' : S} {OS Ub : Set U64} (hks : HeapKsOff H (L.ksb s)) (hS : SlotKs OS (L.ksb s))
    (hU : KsU Ub (L.ksb s)) (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64) (w : WritesIn st s s' (KsFoot H OS Ub (L.ksb s)))
    {b : U64} (hb : AsW (L.ksb s) b) (hal : Aligned b) : L.mem s' b = L.mem s b :=
  w.2.2 b hal (asW_not_ksFoot hks hS hU hkw hb)

section top
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **`untyped::decode` writes no ASID-table word** (module docstring). -/
theorem untyped.decode.tabK (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc Ub Pt : Set U64} {Z : U64 → Nat} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s0) Pt) (a : A) (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      WritesIn st s0 s' (fun b => ¬ AsW (L.ksb s0) b) ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  obtain ⟨Ac', hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  have F : TabF st H Cs OS s0 := TabF.of hvr q B.ly.ksw R.core0
  have hX : ∀ OS1 : Set U64, (∀ x ∈ OS1, x ∈ OS) → ∀ x ∈ OS1, ∀ o : U64, o.val < 32 → o.val % 8 = 0 →
      wa x o ∉ {b | AsW (L.ksb s0) b} := fun OS1 hs x hx o ho _ hT =>
    F.os _ hT ⟨x, hs x hx, by rw [wv (R.os.fit x (hs x hx)) ho]; omega, by rw [wv (R.os.fit x (hs x hx)) ho]; omega⟩
  have hKs : dev = false → (L.ksb s0).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s0).val := fun hd => by
    subst hd
    exact (R.stz.2.2 slot R.src p sb fi R.cap).2
  refine untyped.decode.decG (P := fun _ s' => WritesIn st s0 s' (fun b => ¬ AsW (L.ksb s0) b)) hA a lbl len slot
    buf p sb fi dev (fun _ => WritesIn.refl _ _) (fun h => (hfm.noShare h).elim)
    fun s2 reset aligned nt us dest off win e hU => ?_
  obtain ⟨-, w⟩ := restart_frame (OS := OS) R.os q e
  have w2 : WritesIn st s0 s2 (fun b => ¬ AsW (L.ksb s0) b) := WritesIn.monoA w fun b _ hb' hT => by
    rcases hb' with e' | e'
    · exact F.tcb R.heap q.curT (K := layout.tcb.STATE) (by simp) hT e'.symm
    · exact F.node rfl F.cur F.ncur (by simp) hT e'.symm
  have fin : ∀ {s1 s' : S} {H1 : Heap} {wk : Prop} {base z : U64} {j : Nat} {G : U64 → Prop},
      (∀ t, H1 t = some .tcb → H t = some .tcb) →
      (∀ b, AsW (L.ksb s0) b → wk → ¬ (base.val ≤ b.val ∧ b.val < base.val + j * 2 ^ z.val)) →
      WritesIn st s0 s1 (fun b => ¬ AsW (L.ksb s0) b ∨ G b) → (∀ b, AsW (L.ksb s0) b → ¬ G b) →
      WritesIn st s1 s' (RFw st H1 (H.frame ∪ {b | AsW (L.ksb s0) b}) s1 wk base z j) →
      WritesIn st s0 s' (fun b => ¬ AsW (L.ksb s0) b) := fun hsub hwin w1 hG wE =>
    WritesIn.monoA (w1.trans wE) fun b _ hb' hT => by
      rcases hb' with (h | h) | h
      · exact h hT
      · exact hG b hT h
      · exact F.notRFw R.heap hsub (w1.1) hwin hT h
  have hwR : dev = false →
      ∀ b, AsW (L.ksb s0) b → WKA nt → ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
    fun hd b hT _ ⟨g1, g2⟩ => by
      have h1 := (CrtA.of_args R hU).pa
      have h2 := (CrtA.of_args R hU).aw
      exact F.reg (hKs hd) hT ⟨by omega, by omega⟩
  have hwD : dev = true →
      ∀ b, AsW (L.ksb s0) b → WKA nt → ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
    intro hd _ _ hw
    obtain ⟨a1, a2, a3⟩ := (UtArgs.arithA R.ty R.ext R.cap R.utv hU).1 hd
    unfold WKA at hw; omega
  cases reset
  · have C := (CrtP.of0 R e hU).widen (hX OS fun _ h => h)
    cases dev
    · have hb0 : 0 < aligned.val :=
        lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R hU).pa
      refine WP.spec_mono (untyped.retype.liveR hA C hb0 a) ?_
      rintro ⟨r, s', a'⟩ ⟨E, -⟩
      exact fin (G := fun _ => False) (fun _ h => h) (hwR rfl) (WritesIn.mono w2 fun b h => Or.inl h) (fun _ _ h => h) E.fr
    · refine WP.spec_mono (untyped.retype.liveD C a) ?_
      rintro ⟨r, s', a'⟩ ⟨E, -⟩
      exact fin (G := fun _ => False) (fun _ h => h) (hwD rfl) (WritesIn.mono w2 fun b h => Or.inl h) (fun _ _ h => h) E.fr
  cases dev
  · have hb0 : 0 < aligned.val :=
      lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R hU).pa
    refine WP.spec_mono (untyped.retype.stZFCRUG hA R e a hU (fun _ _ s' => WritesIn st s0 s' (fun b => ¬ AsW (L.ksb s0) b))
      (fun s1 _ _ hw1 _ => WritesIn.monoA (w2.trans hw1) fun b _ hb' hT => Or.elim hb' (· hT)
        (F.rst w.1 w.2.1 (hKs rfl) R.src (R.os.fit slot R.src) hT))
      (fun s1 a1 hw1 _ C H' _ _ _ _ => by
        have C' := C.widen (hX _ fun x hx => hx.1)
        refine WP.spec_mono (untyped.retype.liveR hA C' hb0 a1) ?_
        rintro ⟨r, s', a'⟩ ⟨E, -⟩
        exact fin (fun t ht => (Heap.drop_eq_some.1 ht).2) (hwR rfl) (w2.trans hw1)
          (fun b hT => F.rst w.1 w.2.1 (hKs rfl) R.src (R.os.fit slot R.src) hT) E.fr)) ?_
    rintro ⟨r, s', a'⟩ ⟨_, _, _, _, _, _, hK⟩
    exact hK
  · refine WP.spec_mono (untyped.retype.stZFCRdUG hA R e a hU
      (fun _ _ s' => WritesIn st s0 s' (fun b => ¬ AsW (L.ksb s0) b))
      (fun s1 a1 hw1 _ C H' _ _ _ _ => by
        refine WP.spec_mono (untyped.retype.liveD (C.widen (hX OS fun _ h => h)) a1) ?_
        rintro ⟨r, s', a'⟩ ⟨E, -⟩
        exact fin (fun _ h => h) (hwD rfl) (w2.trans hw1)
          (fun b hT h => F.slotw R.src (R.os.fit slot R.src) hT h) E.fr)) ?_
    rintro ⟨r, s', a'⟩ ⟨_, _, _, _, _, _, hK⟩
    exact hK

set_option maxHeartbeats 2000000 in
/-- **`untyped::decode` keeps `SysL` and carries `PoolObj`** (module docstring). -/
theorem untyped.decode.poolObj (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc Ub Pt : Set U64} {Z : U64 → Nat} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s0) Pt) (hPN : PoolNamed st OS s0) (a : A) (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ (PoolObj st H s0 → PoolObj st H' s') ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  refine WP.spec_mono (WP.spec_and (untyped.decode.sysLZ hA D P B hcap hfm a lbl len buf
    (fun H' _ _ => ∀ q, (∃ y ∈ OS, ∃ b, capA st s0 y = .AsidPool q b) → H q = some (.other 12) →
      H' q = some (.other 12)) (fun _ _ h => h)
    fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win U X _ hR q ⟨y, hy, b, hc⟩ hq => by
      rcases hR with rfl | ⟨rfl, ⟨v, he⟩, rfl, rfl⟩
      · exact U.grow q _ hq
      · rcases X.kept q _ hq with h1 | ⟨i1, i2⟩
        · exact U.grow q _ h1
        · exfalso
          obtain ⟨G0, par0, hT0, -, -⟩ := B.sys.stz.1.1.tree
          cases v
          have hno := cdt.ensure_no_children.noKey P.os hT0.utRangeOrd B.sys.stz.1.2.1 R.src R.cap he
          have h := hno y hy (by rw [hc]; exact RngKeyA.ap q b)
          rw [hc, ptrA_ap] at h
          simp only [HKind.bits, Nat.reducePow] at i2
          exact h ⟨i1, by omega⟩)
    (untyped.decode.tabK hA D P B hcap hfm hvr a lbl len buf)) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨H', OS', hS, hI⟩, hW⟩
  refine ⟨H', OS', hS, fun hPO i => ?_⟩
  have hm : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s0 (wa (L.ksb s0) (AtOff i)) := by
    rw [hW.1]
    exact hW.2.2 _ (hvr.al _ (Or.inr (asW_at _ i))) fun h => h (asW_at _ i)
  rw [vspace.asid_table.eq, hm]
  refine (WP.spec_ok _).2 fun hne => ?_
  have h0 := hPO i
  rw [vspace.asid_table.eq] at h0
  have hn := hPN i
  rw [vspace.asid_table.eq] at hn
  exact hI _ ((WP.spec_ok _).1 hn hne) ((WP.spec_ok _).1 h0 hne)

/-- **The untyped arm of `decode_invocation` carries `PoolObj`** (as S1aRetype's `untyped_s1a`). -/
theorem syscall.decode_invocation.untyped_poolObj (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc Ub Pt : Set U64}
    {Z : U64 → Nat} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s0) Pt) (hPN : PoolNamed st OS s0) (a : A)
    (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ (PoolObj st H s0 → PoolObj st H' s') ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact untyped.decode.poolObj hA D P B hcap hfm hvr hPN a lbl len buf

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
