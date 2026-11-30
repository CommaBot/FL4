/-
P1 (aarch64, gen 99): **the CNode-object and IPC-buffer-slot placement facts** `CnOmega` and `BufHold` (Architect
ruling of 2026-11-29 02:27Z, item 2; handoff §102's counterexample `CNode t 2 g b` with `t` a TCB).

* **`CnOmega st H OS s`** (l4v `valid_cap`'s `cap_table_at`): every `OS` slot's cap satisfies **`CnOP H`** — a
  `CNode p r g b` cap names an `other` heap object of size `r + 5` at `p` (QueueRetype's `newKind 4`; l4v's
  `cap_table_at` itself — the ruling's slots form, every `slotIdx p i`, `i < 2 ^ r`, an `H.omega` word, is
  **`CnOP.slot_omega`**; the object form makes the reset's heap drop MdbFrC's `FrameOK.reset` argument), and a
  `Zombie p t n`'s base is an `H.omega` word or a TCB (`H.tcbs`). A cap-local invariant (MdbCapI's `CapInv`).
* **`BufHold st H OS s`** (l4v `tcb_cap_cases`' buffer-slot validity): every `OS` slot that is an IPC-buffer slot
  (`BufS H.tcbs`, TCB slot index 2) holds `Null` or a non-device `Frame` cap (**`BufCap`**; tcb.rs `install_buffer`
  installs only frames, the decode rejecting device frames, tcb.rs:334–335).
* **Placement.** **`omega_notBufS`** (`HeapOK.disj`: an `H.omega` word lies in a non-TCB object, `t + 64` in TCB
  `t`); with QueueZombieB's `tcb_notBufS`, **`CnOP.slot_notBufS`** / **`CnOP.zbase_notBufS`**: a CNode cap's slots
  and a `Zombie`'s base are no IPC-buffer slots.
* **The lookup** **`lookup_op_inB`**: the CNode operations' lookup from a held `RootOK` root returns a slot of `OS`
  that is no IPC-buffer slot (MdbCovL's `lookup_op_cov`: the slot is `SlotCov`, a slot of a held CNode cap).
* **The deletion loop** (`BufInv` = `CnOmega ∧ BufHold` as one slot-indexed predicate **`BQ`**, **`BufInv.map`**:
  every `OS` slot keeps its cap, is nulled, or gets a `CnOP` cap off `BufS`): **`LoopME.bufM`** adds `BufInv` to a
  `LoopME` field whose invariant gives `MdbS`, with `Zr ∧ ZrB` (**`ZrB`**: the `Zombie`'s slot off `BufS`, its base an
  `Ω` word or a TCB) — `fin` (QueueZombieQ's `finXQG` `OKA`; the remainder's base, **`finXQ_obj`**: QueueZombieP's
  `remP` for `ZS` caps, `FinKT`'s `Null` for `K` caps), `setz` / `setd` (the `Zombie` write), `swap` (MdbCapI's
  `cdt.cap_swap_for_delete.capx`; both slots off `BufS`), `pre` (`OSKeep`), `emp` (`cdt.empty_slot.capsJ`).

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbLive
import Fl4ProofsA64.P1.QueueZombieB
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Ω Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64}

/-! ## The facts -/

/-- **A cap's object placement** (module docstring, l4v `cap_table_at`): a CNode cap names an `other` heap object of
its size (`radix + 5`; its slots are then `Ω` words, `CnOP.slot_omega`), a `Zombie`'s base is an `Ω` word or a
TCB. -/
def CnOP (H : Heap) (c : capability.Cap) : Prop :=
  (∀ p r g b, c = .CNode p r g b → H p = some (.other (r.val + 5))) ∧
  (∀ p t n, c = .Zombie p t n → p ∈ H.omega ∨ p ∈ H.tcbs)

/-- **Every `OS` slot's cap is `CnOP`** (module docstring). -/
def CnOmega (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s : S) : Prop :=
  CapInv st (CnOP H) OS s

/-- **An IPC-buffer slot's cap**: `Null` or a non-device frame. -/
def BufCap (c : capability.Cap) : Prop :=
  c = .Null ∨ ∃ ptr size rights x1 x2 x3 x4, c = .Frame ptr size rights false x1 x2 x3 x4

/-- **Every IPC-buffer slot of `OS` holds a `BufCap`** (module docstring, l4v `tcb_cap_cases`). -/
def BufHold (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s : S) : Prop :=
  ∀ x ∈ OS, x ∈ BufS H.tcbs → BufCap (capA st s x)

/-- `CnOmega ∧ BufHold` as one slot-indexed predicate. -/
def BQ (H : Heap) (y : U64) (c : capability.Cap) : Prop := CnOP H c ∧ (y ∈ BufS H.tcbs → BufCap c)

/-- `CnOmega ∧ BufHold` as one slot-indexed invariant. -/
def BufInv (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s : S) : Prop :=
  ∀ y ∈ OS, BQ H y (capA st s y)

theorem BufInv.of {s : S} (hc : CnOmega st H OS s) (hb : BufHold st H OS s) : BufInv st H OS s :=
  fun y hy => ⟨hc y hy, hb y hy⟩

theorem BufInv.cn {s : S} (h : BufInv st H OS s) : CnOmega st H OS s := fun y hy => (h y hy).1

theorem BufInv.bh {s : S} (h : BufInv st H OS s) : BufHold st H OS s := fun y hy => (h y hy).2

theorem CnOP.null : CnOP H .Null := ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

theorem BufCap.null : BufCap .Null := Or.inl rfl

theorem BQ.null {y : U64} : BQ H y .Null := ⟨CnOP.null, fun _ => BufCap.null⟩

/-- **Boot**: null `OS` slots. -/
theorem BufInv.empty {s : S} (h : ∀ x ∈ OS, capA st s x = .Null) : BufInv st H OS s :=
  fun y hy => by rw [h y hy]; exact BQ.null

/-- A `CnOP` cap at a slot off `BufS` is `BQ`. -/
theorem BQ.off {y : U64} {c : capability.Cap} (hc : CnOP H c) (hy : y ∉ BufS H.tcbs) : BQ H y c :=
  ⟨hc, fun h => absurd h hy⟩

/-- A slot holding a cap that is no `BufCap` is off `BufS`. -/
theorem BQ.notBuf {y : U64} {c : capability.Cap} (h : BQ H y c) (hc : ¬ BufCap c) : y ∉ BufS H.tcbs :=
  fun hy => hc (h.2 hy)

/-- (gen 100) **`BufHold`: a slot holding a cap that is no `BufCap` is off `BufS`.** -/
theorem BufHold.notBuf {s : S} (h : BufHold st H OS s) {x : U64} (hx : x ∈ OS) {c : capability.Cap}
    (hc : obj.Slot.cap st x s = ok c) (hn : ¬ BufCap c) : x ∉ BufS H.tcbs := fun hb => hn (by
  have e : capA st s x = c := okinj ((capA_eq s x).symm.trans hc)
  have := h x hx hb
  rwa [e] at this)

theorem bufCap_cnode {p r g b : U64} : ¬ BufCap (.CNode p r g b) := by
  rintro (h | ⟨_, _, _, _, _, _, _, h⟩) <;> cases h

theorem bufCap_thread {p : U64} : ¬ BufCap (.Thread p) := by
  rintro (h | ⟨_, _, _, _, _, _, _, h⟩) <;> cases h

theorem bufCap_zombie {p t n : U64} : ¬ BufCap (.Zombie p t n) := by
  rintro (h | ⟨_, _, _, _, _, _, _, h⟩) <;> cases h

theorem bufCap_ut {p b i : U64} {d : Bool} : ¬ BufCap (.Untyped p b i d) := by
  rintro (h | ⟨_, _, _, _, _, _, _, h⟩) <;> cases h

/-- **`BufInv` along a cap map**: every `OS` slot keeps its cap, is nulled, or gets a `CnOP` cap off `BufS`. -/
theorem BufInv.map {s s' : S} (h : BufInv st H OS s)
    (hc : ∀ y ∈ OS, capA st s' y = .Null ∨ capA st s' y = capA st s y ∨
      (y ∉ BufS H.tcbs ∧ CnOP H (capA st s' y))) : BufInv st H OS s' := by
  intro y hy
  rcases hc y hy with e | e | ⟨hb, hn⟩
  · rw [e]; exact BQ.null
  · rw [e]; exact h y hy
  · exact BQ.off hn hb

/-! ## Placement -/

/-- **An `Ω` word is no IPC-buffer slot** (module docstring). -/
theorem omega_notBufS (hH : HeapOK H) {w : U64} (hw : w ∈ H.omega) : w ∉ BufS H.tcbs := by
  rintro ⟨t, ht, e⟩
  obtain ⟨-, q, k, hq, hk, hin⟩ := hw
  have ht' : H t = some .tcb := ht
  by_cases hqt : q = t
  · subst hqt
    rw [ht'] at hq
    cases hq
    rcases hk with h | ⟨z, h⟩ | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
  have hf := hH.fits t .tcb ht'
  have hd := hH.disj t .tcb q k ht' hq (Ne.symm hqt)
  have h4 : (2 : Nat) ^ HKind.tcb.bits = 4096 := rfl
  rw [h4] at hf hd
  rw [sbWordA_eq] at e
  have ev : w.val = t.val + 64 := by
    rw [← e]
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  obtain ⟨h1, h2⟩ := hin
  omega

set_option maxHeartbeats 1000000 in
/-- **A CNode cap's slots are `Ω` words** (the slots form of `cap_table_at`: aligned words of its `other` object). -/
theorem CnOP.slot_omega (hH : HeapOK H) {p r g b : U64} (h : CnOP H (.CNode p r g b)) {i : U64}
    (hi : i.val < 2 ^ (r.val % 64)) : slotIdx p i ∈ H.omega := by
  have hp := h.1 p r g b rfl
  have ha := hH.align p _ hp
  have hf := hH.fits p _ hp
  have hl := hH.lt64 p _ hp
  simp only [HKind.bits] at ha hf hl
  rw [Nat.mod_eq_of_lt (by omega)] at hi
  have hK : 2 ^ (r.val + 5) = 2 ^ r.val * 32 := by rw [pow_add]; norm_num
  have h1 : i.val * 32 < 2 ^ 64 := by omega
  have h2 : p.val + i.val * 32 < 2 ^ 64 := by omega
  have hv : (slotIdx p i).val = p.val + i.val * 32 := by
    unfold slotIdx
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  have h8 : 8 ∣ 2 ^ (r.val + 5) := by
    rw [show r.val + 5 = 3 + (r.val + 2) by omega, pow_add]; exact Dvd.intro _ rfl
  have hm8 := Nat.mod_mod_of_dvd p.val h8
  refine ⟨?_, p, .other (r.val + 5), hp, Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), ?_⟩
  · show (slotIdx p i).val % 8 = 0
    rw [hv]; omega
  · refine ⟨?_, ?_⟩ <;> (try simp only [HKind.bits]) <;> rw [hv] <;> omega

/-- The slot index 0 of a pointer is the pointer. -/
theorem CnOP.cbase (hH : HeapOK H) {p r g b : U64} (h : CnOP H (.CNode p r g b)) : p ∈ H.omega := by
  have := CnOP.slot_omega hH h (i := 0#u64) (by simp)
  rwa [slotIdx0] at this

/-- **A CNode cap's slots are no IPC-buffer slots.** -/
theorem CnOP.slot_notBufS (hH : HeapOK H) {p r g b : U64} (h : CnOP H (.CNode p r g b)) {i : U64}
    (hi : i.val < 2 ^ (r.val % 64)) : slotIdx p i ∉ BufS H.tcbs :=
  omega_notBufS hH (CnOP.slot_omega hH h hi)

/-- **A `Zombie`'s base is no IPC-buffer slot.** -/
theorem CnOP.zbase_notBufS (hH : HeapOK H) {p t n : U64} (h : CnOP H (.Zombie p t n)) : p ∉ BufS H.tcbs := by
  rcases h.2 p t n rfl with h' | h'
  · exact omega_notBufS hH h'
  · exact tcb_notBufS hH h'

/-! ## The reset's heap drop -/

/-- **A kept physical non-untyped cap's base is off a reset's region** (MdbFrC's `FrameOK.reset` argument: a cap
meeting the region is a descendant of the untyped, which has none, or an ancestor, which is untyped). -/
theorem reset_base_off {s : S} {par : U64 → Option U64} (hU : UtInvA st OS par s) {u p b i : U64} {d : Bool}
    (hu : u ∈ OS) (hcu : capA st s u = .Untyped p b i d) (hnd : ∀ y, ¬ Mdb.Desc par y u) {y : U64} (hy : y ∈ OS)
    (hyu : y ≠ u) (hp : physA (capA st s y) = true) (hn : isUtA (capA st s y) = false)
    (hin : p.val ≤ baseA (capA st s y) ∧ baseA (capA st s y) < p.val + 2 ^ b.val) : False := by
  obtain ⟨rb, rt, -⟩ := ut_rangeA (capA_ut_b hcu) (by
    have := hU.reg u hu (by rw [hcu]; exact physA_ut _ _ _ _); rwa [hcu] at this)
  have hr := hU.reg y hy hp
  have h1 := Nat.one_le_two_pow (n := b.val)
  have hDj : ¬ DisjA (capA st s y) (capA st s u) := by unfold DisjA; rw [hcu, rb, rt]; omega
  rcases hU.drange u hu p b i d hcu y hy hyu hp hDj with g | g
  · exact hnd y g
  · have := hU.anc y u g (by rw [hcu]; rfl)
    rw [hn] at this; cases this

/-- **An object off the region survives the drop** (`RegionIn`: a dropped object lies inside the region). -/
theorem reset_obj_kept {lo hi : Nat} (hR : RegionIn H lo hi) {q w : U64} {k : HKind} (hq : H q = some k)
    (hin : InObj q k w) (hoff : ¬ (lo ≤ w.val ∧ w.val < hi)) : (H.drop (RegionD H lo hi)) q = some k := by
  refine Heap.drop_eq_some.2 ⟨fun hD => hoff ?_, hq⟩
  unfold RegionD at hD; rw [hq] at hD; simp only [Option.elim] at hD
  have := hR q k hq hD
  obtain ⟨h1, h2⟩ := hin
  constructor <;> omega

set_option maxHeartbeats 1000000 in
/-- **`CnOP` of a kept cap survives the reset's heap drop** (module docstring). -/
theorem CnOP.reset (hH : HeapOK H) {s : S} {par : U64 → Option U64} (hU : UtInvA st OS par s) {u p b i : U64}
    {d : Bool} (hu : u ∈ OS) (hcu : capA st s u = .Untyped p b i d) (hnd : ∀ y, ¬ Mdb.Desc par y u)
    (hR : RegionIn H p.val (p.val + 2 ^ b.val)) {y : U64} (hy : y ∈ OS) (hyu : y ≠ u)
    (h : CnOP H (capA st s y)) : CnOP (H.drop (RegionD H p.val (p.val + 2 ^ b.val))) (capA st s y) := by
  refine ⟨fun q r g b' hc => ?_, fun q t n hc => ?_⟩
  · have hq := h.1 q r g b' hc
    have hl := hH.lt64 q _ hq
    simp only [HKind.bits] at hl
    have hq0 : InObj q (.other (r.val + 5)) q := ⟨le_refl _, Nat.lt_add_of_pos_right Nat.one_le_two_pow⟩
    exact reset_obj_kept hR hq hq0 fun hin => reset_base_off hU hu hcu hnd hy hyu
      (by rw [hc]; exact physA_cnode q r g b') (by rw [hc]; rfl) (by rw [hc]; unfold baseA; rw [ptrA_cnode]; exact hin)
  · have hoff : ¬ (p.val ≤ q.val ∧ q.val < p.val + 2 ^ b.val) := fun hin =>
      reset_base_off hU hu hcu hnd hy hyu (by rw [hc]; exact physA_zombie q t n) (by rw [hc]; rfl)
        (by rw [hc]; unfold baseA; rw [ptrA_zombie]; exact hin)
    rcases h.2 q t n hc with ⟨ha, q', k, hq', hk, hin⟩ | ht
    · exact Or.inl ⟨ha, q', k, reset_obj_kept hR hq' hin hoff, hk, hin⟩
    · have ht' : H q = some .tcb := ht
      exact Or.inr (show (H.drop _) q = some .tcb from reset_obj_kept hR ht'
        ⟨le_refl _, Nat.lt_add_of_pos_right Nat.one_le_two_pow⟩ hoff)

/-! ## The lookup -/

set_option maxHeartbeats 1000000 in
/-- **The CNode operations' lookup from a held `RootOK` root returns a slot of `OS` off `BufS`** (module docstring;
MdbCovL's `lookup_op_cov` and `CnOmega` of the CNode cap holding the slot). -/
theorem lookup_op_inB (hH : HeapOK H) {s : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hC : CnOmega st H OS s)
    (b0 : Bool) (c : capability.Cap) (hc : RootOK OS c) (hh : Held st OS s c) (i d : U64) :
    cspace.lookup_slot_for_cnode_op st s b0 c i d ⦃ r => ∀ x, r = .Ok x → x ∈ OS ∧ x ∉ BufS H.tcbs ⦄ :=
  WP.spec_mono (lookup_op_cov hT b0 c hc hh i d) fun r hr x e => by
    obtain ⟨hx, z, hz, p, r', g, b, hcz, j, hj, rfl⟩ := hr x e
    exact ⟨hx, CnOP.slot_notBufS hH (by rw [← hcz]; exact hC z hz) hj⟩

/-- **The CNode operations' target lookup returns a slot of `OS` off `BufS`.** -/
theorem lookup_tgt_inB (hH : HeapOK H) {s : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hC : CnOmega st H OS s)
    (c : capability.Cap) (hc : RootOK OS c) (hh : Held st OS s c) (i d : U64) :
    cspace.lookup_target_slot st s c i d ⦃ r => ∀ x, r = .Ok x → x ∈ OS ∧ x ∉ BufS H.tcbs ⦄ :=
  lookup_op_inB hH hT hC false c hc hh i d

/-! ## The CNode decode -/

set_option maxHeartbeats 1000000 in
/-- **`CnOP` passes along `AlikeA ∧ FE`** (a CNode result has the source's base and radix: `AlikeA`'s class; a
`Zombie` result is the same `Zombie`: `FE`). -/
theorem CnOP.al {d c : capability.Cap} (ha : AlikeA d c) (hf : FE d c) (h : CnOP H c) : CnOP H d := by
  refine ⟨fun p r g b hd => ?_, fun p t n hd => h.2 p t n (hf.2.1 p t n hd)⟩
  subst hd
  obtain ⟨hcl, hkd⟩ := ha.2 (ha.1.1 (RngKeyA.cnode p r g b))
  cases c
  all_goals (try (exfalso; simp [kindA] at hkd; done))
  rename_i p' r' g' b'
  simp only [clsA, ptrA_cnode, sizeA_cnode, Prod.mk.injEq] at hcl
  obtain ⟨e1, e2⟩ := hcl
  have e3 : r = r' := by
    have := congrArg UScalar.val e2
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, fl4_abi.consts.bits.SLOT] at this
    have h1 := r.hBounds; have h2 := r'.hBounds
    simp [U64.size_def, U64.numBits] at h1 h2
    exact UScalar.eq_of_val_eq (by omega)
  subst e1; subst e3
  exact h.1 p r g' b' rfl

/-- **`move_cap` into a slot off `BufS` keeps `BufInv`** (the source emptied, the destination `AlikeA ∧ FE` it). -/
theorem cdt.move_cap.bufS (hO : OSOK T Ω Sg OS) : MvStepW st OS (fun y => y ∉ BufS H.tcbs) (BufInv st H OS) := by
  intro a nc x y hyW hma hq hx hy hxy hyc hw _ hal hf _
  obtain ⟨pp, nn⟩ := hma.lnk hO hx
  refine WP.spec_mono (cdt.move_cap.lrF hO (LR.self a) hx hy hxy hyc hw pp nn) ?_
  rintro s' ⟨-, -, ed, es, ek⟩
  refine hq.map fun z hz => ?_
  by_cases a1 : z = y
  · subst a1; rw [ed]; exact Or.inr (Or.inr ⟨hyW, CnOP.al hal hf (hq x hx).1⟩)
  · by_cases a2 : z = x
    · subst a2; rw [es]; exact Or.inl rfl
    · exact Or.inr (Or.inl (ek z hz a2 a1))

/-- **`insert_with_cap` into a slot off `BufS` keeps `BufInv`** (the source kept or made a full `Untyped`). -/
theorem cdt.insert_with_cap.bufS (hO : OSOK T Ω Sg OS) :
    InsStepW st OS (fun y => y ∉ BufS H.tcbs) (BufInv st H OS) := by
  intro a nc sc x y hyW hma hq hx hy hxy hyc hsc hsc0 hw _ hal _ _ hf _
  obtain ⟨-, nn⟩ := hma.lnk hO hx
  refine WP.spec_mono (spec_andA (cdt.insert_with_cap.lrF hO (LR.self a) hx hy hxy hyc hsc hsc0 hw nn)
    (cdt.insert_with_cap.srcU hO hx hy hxy hsc hw nn)) ?_
  rintro s' ⟨⟨-, -, ed, -, -, ek, -⟩, hU⟩
  refine hq.map fun z hz => ?_
  by_cases a1 : z = y
  · subst a1; rw [ed]
    exact Or.inr (Or.inr ⟨hyW, CnOP.al hal hf (by rw [← hsc]; exact (hq x hx).1)⟩)
  · by_cases a2 : z = x
    · subst a2
      rcases hU.1 with e | ⟨p, b, i, e0, i1, es, e1, -⟩
      · exact Or.inr (Or.inl (e.trans hsc.symm))
      · have hq' := hq z hz
        rw [hsc, es] at hq'
        rw [e1]
        exact Or.inr (Or.inr ⟨hq'.notBuf bufCap_ut, (fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩)
    · exact Or.inr (Or.inl (ek z hz a2 a1))

/-- **`swap` of two slots off `BufS` keeps `BufInv`** (the caps exchanged, each `AlikeA ∧ FE` the replaced one). -/
theorem cdt.swap.bufS (hO : OSOK T Ω Sg OS) : SwStepW st OS (fun y => y ∉ BufS H.tcbs) (BufInv st H OS) := by
  intro a c1 c2 x1 x2 h1W h2W hma hq hx1 hx2 hne hs1 hs2 hw1 hw2 _ _ ha1 ha2 hf1 hf2
  obtain ⟨p1, n1⟩ := hma.lnk hO hx1
  obtain ⟨p2, n2⟩ := hma.lnk hO hx2
  refine WP.spec_mono (cdt.swap.lrWF hO (LR.self a) hx1 hx2 hne hs1 hs2 hw1 hw2 p1 n1 p2 n2) ?_
  rintro s' ⟨-, -, e1, e2, ek⟩
  refine hq.map fun y hy => ?_
  by_cases a1 : y = x1
  · subst a1; rw [e1]; exact Or.inr (Or.inr ⟨h1W, CnOP.al ha2 hf2 (hq x2 hx2).1⟩)
  · by_cases a2 : y = x2
    · subst a2; rw [e2]; exact Or.inr (Or.inr ⟨h2W, CnOP.al ha1 hf1 (hq x1 hx1).1⟩)
    · exact Or.inr (Or.inl (ek y hy a1 a2))

set_option maxHeartbeats 1000000 in
/-- **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `BufInv`** (MdbUZS's `cnodeQW` at
`W = (· ∉ BufS)`: the target and pivot lookups by `lookup_op_inB`), from a held `RootOK` root. -/
theorem cnode.decode.cnode_buf {A : Type _} {ar : machine.Arch A} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s)
    (hm : MdbST st OS s) (hB : BufInv st H OS s) {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A)
    {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hh : Held st OS s c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => BufInv st H OS s' ⦄ :=
  cnode.decode.cnodeQW hO hW q hT hm hB (fun _ k _ => hB.map fun y hy => Or.inr (Or.inl (k.capA hy)))
    (cdt.move_cap.bufS hO) (cdt.insert_with_cap.bufS hO) (cdt.swap.bufS hO) a hl c hx
    (lookup_tgt_inB hH hT hB.cn c hc hh)
    fun e0 he hn i d => lookup_op_inB hH hT hB.cn true _ (RootOK.of_slot hT (hx e0 he hn) (capA_eq s e0))
      ⟨e0, hx e0 he hn, rfl⟩ i d

/-! ## The deletion loop -/

/-- **The deletion's `Zombie` placement** (module docstring): the slot off `BufS`, the base an `Ω` word or a TCB. -/
def ZrB (H : Heap) (x p : U64) : Prop := x ∉ BufS H.tcbs ∧ (p ∈ H.omega ∨ p ∈ H.tcbs)

/-- A slot holding a `Zombie` gives `ZrB`. -/
theorem ZrB.of_zombie {s : S} (h : BufInv st H OS s) {x p t n : U64} (hx : x ∈ OS)
    (hz : capA st s x = .Zombie p t n) : ZrB H x p :=
  ⟨(h x hx).notBuf (by rw [hz]; exact bufCap_zombie), (h x hx).1.2 p t n hz⟩

/-- **A `Zombie` write at a `ZrB` slot keeps `BufInv`.** -/
theorem obj.Slot.set_cap.bufZ (hO : OSOK T Ω Sg OS) {s : S} {x p t n : U64} (hx : x ∈ OS) (hp : Canon p)
    (h : BufInv st H OS s) (hz : ZrB H x p) :
    obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => BufInv st H OS s' ⦄ := by
  rw [set_cap_zombie, WP.spec_ok]
  refine h.map fun y hy => ?_
  by_cases e : y = x
  · subst e
    rw [capA_wr2_self hO hy (decode_zw p t n hp)]
    exact Or.inr (Or.inr ⟨hz.1, (fun _ _ _ _ e' => by cases e'), (fun p' t' n' e' => by cases e'; exact hz.2)⟩)
  · exact Or.inr (Or.inl (capA_wr2_other hO hx hy e))

section fld
variable {A : Type _} {ar : machine.Arch A} {D Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The remainder of an `XQF` cap's finalisation is a `Zombie` only of the cap's object** (module docstring). -/
theorem finXQ_obj (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub)
    {kb : U64} (hK : FinKT st ar kb Pt Ty K) {s0 s : S} (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s)
    (hIO : IrqOK OS D (L.ksb s0)) (hN : IrqN st (L.ksb s0) s) (hY : Ty s) (hk : L.ksb s = kb) {x : U64}
    (hx : x ∈ OS) {c : capability.Cap} (hc : obj.Slot.cap st x s = ok c)
    (hX : ZQ K Vc D Scs T (L.idleW s) (L.mem s (scA (L.idleW s))) x c) (a : A) (fin : Bool) :
    objects.finalise_cap st ar s a c fin false ⦃ r => ∀ p t n, r.1.1 = .Zombie p t n → ObjPtr c p ⦄ := by
  rcases hX with ⟨hz, -⟩ | hk'
  · exact remP hP hO hA hV h hIO hN hx hc hz a fin
  · exact WP.spec_mono (hK s a c fin hY hk hk') fun r hr p t n e => by simp [hr.1] at e

/-- **`ZrB` of the remainder's base** from `ObjPtr` (CNode: its slot 0; Thread: `DelCapOK`; Zombie: `CnOP`). -/
theorem ZrB.of_obj (hH : HeapOK H) {s0 s : S}
    (h : JV st H.tcbs Cs H.omega H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hB : BufInv st H OS s) {x : U64} (hx : x ∈ OS)
    {c : capability.Cap} (hc : obj.Slot.cap st x s = ok c) {p : U64} (ho : ObjPtr c p) : ZrB H x p := by
  have e : capA st s x = c := okinj ((capA_eq s x).symm.trans hc)
  have hq := hB x hx
  rw [e] at hq
  rcases ho with ⟨r, g, b, rfl⟩ | rfl | ⟨t, n, rfl⟩
  · exact ⟨hq.notBuf bufCap_cnode, Or.inl (hq.1.cbase hH)⟩
  · have hty := (h.1.2 x hx).1 _ (by rw [DPF.slot_cap_dec] at hc; exact hc)
    exact ⟨hq.notBuf bufCap_thread, Or.inr (hty.1.2.2.2.2.2 p rfl)⟩
  · exact ⟨hq.notBuf bufCap_zombie, hq.1.2 p t n rfl⟩

set_option maxHeartbeats 1000000 in
/-- **`BufInv` added to a `LoopME` field whose invariant gives `MdbS`** (module docstring). -/
theorem LoopME.bufM {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Em : S → U64 → Prop}
    (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hH : HeapOK H) (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0))
    (hap : IrqStApart OS (L.ksb s0))
    (hM : LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) Zr Em M)
    (hMS : ∀ s, M s → MdbS st OS s) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) (fun s x p t n => Zr s x p t n ∧ ZrB H x p) Em
      (fun s => M s ∧ BufInv st H OS s) where
  fin s a x c f hC m hx hc hX hf := WP.spec_mono (WP.spec_and (hM.fin s a x c f hC m.1 hx hc hX hf)
    (WP.spec_and (finXQG hP hO hA hV hR hK hTy hC hIO hX.2.2 hX.2.1 hC.ksb hx hc hX.1 a f)
      (finXQ_obj hP hO hA hV hK hC hIO hX.2.2 hX.2.1 hC.ksb hx hc hX.1 a f)))
    fun _ ⟨⟨m1, z1, e1⟩, ⟨_, _, k, _⟩, ho⟩ =>
      ⟨⟨m1, m.2.map fun y hy => by
          rcases k y hy with e | ⟨-, e⟩
          · exact Or.inr (Or.inl (okinj ((capA_eq _ y).symm.trans (e.trans (capA_eq s y)))))
          · exact Or.inl (okinj ((capA_eq _ y).symm.trans e))⟩,
        fun p t n h' => ⟨z1 p t n h', ZrB.of_obj hH hC m.2 hx hc (ho p t n h')⟩, e1⟩
  en := hM.en
  setz s x p t n hC m hx hp hz := WP.spec_and (hM.setz s x p t n hC m.1 hx hp hz.1)
    (obj.Slot.set_cap.bufZ hO hx hp m.2 hz.2)
  setd s x p t n hC m hx hp hz he hn := WP.spec_and (hM.setd s x p t n hC m.1 hx hp hz he hn)
    (obj.Slot.set_cap.bufZ hO hx hp m.2 (ZrB.of_zombie m.2 hx (okinj ((capA_eq s x).symm.trans hz))))
  swap s p y hC m hp hy hne hz := by
    obtain ⟨t, n, hz', hn⟩ := hz
    have hzy : capA st s y = .Zombie p t n := okinj ((capA_eq s y).symm.trans hz')
    have zb := ZrB.of_zombie m.2 (hDO hy) hzy
    have hpB : p ∉ BufS H.tcbs := by
      rcases zb.2 with h' | h'
      · exact omega_notBufS hH h'
      · exact tcb_notBufS hH h'
    refine WP.spec_and (hM.swap s p y hC m.1 hp hy hne ⟨t, n, hz', hn⟩)
      (WP.spec_mono (cdt.cap_swap_for_delete.capx hO (hMS s m.1) (hDO hp) (hDO hy) (hDC p hp) (hDC y hy))
        fun s' ⟨e1, e2, ek⟩ => m.2.map fun z hz => ?_)
    by_cases a1 : z = p
    · subst a1; rw [e1]; exact Or.inr (Or.inr ⟨hpB, (m.2 y (hDO hy)).1⟩)
    · by_cases a2 : z = y
      · subst a2; rw [e2]; exact Or.inr (Or.inr ⟨zb.1, (m.2 p (hDO hp)).1⟩)
      · exact Or.inr (Or.inl (ek z hz a1 a2))
  pre s a hC m := WP.spec_mono (WP.spec_and (hM.pre s a hC m.1)
    (sched.preemption_point.jv hP hO hV hC (by rw [hC.ksb]; exact hW)))
    fun r ⟨h1, ⟨_, k, _⟩⟩ => ⟨h1, m.2.map fun y hy => Or.inr (Or.inl (k.capA hy))⟩
  emp s a x cl hC m hx hcl he := WP.spec_mono (WP.spec_and (hM.emp s a x cl hC m.1 hx hcl he)
    (cdt.empty_slot.capsJ hP hO hC hap (hMS s m.1) hx hcl)) fun r ⟨h1, h2⟩ => ⟨h1, m.2.map fun y hy => by
      by_cases e : y = x
      · subst e; exact Or.inl h2.2
      · exact Or.inr (Or.inl (h2.1 y hy e))⟩

end fld

end ST
end R
end W7

end

end Fl4ProofsA64.P1
