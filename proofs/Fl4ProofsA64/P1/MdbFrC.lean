/-
P1 (aarch64, gen 65): **`FrameOK` (MdbNHO) through CNode Copy / Mint / Move / Mutate / Rotate and through the RAM
reset's heap shrink** (Architect ruling of 2026-11-28 07:58Z, item 1).

* **The CNode decode.** MdbUZS's step forms now hand the invariant `FE` (MdbFrE) of each written cap against the cap
  it replaces, so every `OS` slot after a cap step holds a cap `FE` some `OS` slot's cap before (**`FrameOK.fe`**):
  **`cdt.move_cap.frS`** (the source emptied, the destination `FE` the source), **`cdt.insert_with_cap.frS`** (the
  source kept or made a full `Untyped`), **`cdt.swap.frS`** (the caps exchanged); the restart keeps every `OS` cap
  (`FrameOK.keepO`). Top **`cnode.decode.cnode_fr`** (MdbUZS's one traversal `cnode.decode.cnodeQ`), bundle tops
  **`cnode.decode.cnode_stZF`** / **`syscall.decode_invocation.cnode_stZF`** (`StZ H ∧ FrameOK H` before ⇒ after;
  the decode does not change the heap).
* **The reset** (`H.drop (RegionD H p (p + 2^b))`, `OS` shrunk to `OffR`: MdbVUS's model). **`FrameOK.reset`**: a
  live non-device frame of a kept slot other than the reset untyped `u` misses `u`'s region — otherwise it meets it,
  and `UtInvA.drange` makes it a descendant of `u` (excluded by the reset's existing premise that `u` has no MDB
  children, `cdt.ensure_no_children.noDesc`) or an ancestor (then untyped, `UtInvA.anc`) — so its `.other` object
  survives the shrink; **`FrameOK.reset_start`**: the same at the reset's start from `MdbST` (MdbVUS's
  `reset_start` form). `frame_range`: a frame cap's range from `UtInvA.reg` (no wrap).

(gen 70) The three steps and `FrameOK.fe` are MdbCapI's cap-local forms at `FrP` (proofs moved there, statements
unchanged).

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbFrU
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {Sg : Set U64}
variable {H : Heap} {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-! ## The CNode decode -/

/-- **`FrameOK` along a cap map whose every cap is `FE` an `OS` slot's cap before.** -/
theorem FrameOK.fe {Hf : Heap} {s s' : S} (h : FrameOK st Hf OS s)
    (hc : ∀ y ∈ OS, ∃ y0 ∈ OS, FE (capA st s' y) (capA st s y0)) : FrameOK st Hf OS s' :=
  CapInv.fe (P := FrP Hf) h FrP.fe hc

/-- **`move_cap`** keeps `FrameOK` (the source emptied, the destination `FE` the source). -/
theorem cdt.move_cap.frS (hO : OSOK T Ω Sg OS) {Hf : Heap} : MvStep st OS (FrameOK st Hf OS) :=
  cdt.move_cap.ciS (P := FrP Hf) hO FrP.fe

/-- **`insert_with_cap`** keeps `FrameOK` (the new cap `FE` the source, the source kept or made full). -/
theorem cdt.insert_with_cap.frS (hO : OSOK T Ω Sg OS) {Hf : Heap} : InsStep st OS (FrameOK st Hf OS) :=
  cdt.insert_with_cap.ciS (P := FrP Hf) hO FrP.fe

/-- **`swap`** keeps `FrameOK` (the caps exchanged, each `FE` the replaced one). -/
theorem cdt.swap.frS (hO : OSOK T Ω Sg OS) {Hf : Heap} : SwStep st OS (FrameOK st Hf OS) :=
  cdt.swap.ciS (P := FrP Hf) hO FrP.fe

/-- **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `FrameOK`** (module docstring). -/
theorem cnode.decode.cnode_fr {A : Type _} {ar : machine.Arch A}
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s)
    (hm : MdbST st OS s) {Hf : Heap} (hF : FrameOK st Hf OS s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => FrameOK st Hf OS s' ⦄ :=
  cnode.decode.cnodeQ hO hW q hT hm hF (fun _ k _ => hF.keepO k) (cdt.move_cap.frS hO)
    (cdt.insert_with_cap.frS hO) (cdt.swap.frS hO) a hl c hc hx

/-- **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `StZ ∧ FrameOK`.** -/
theorem cnode.decode.cnode_stZF {A : Type _} {ar : machine.Arch A} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s)
    (hSt : StZ st H Cs OS s) (hF : FrameOK st H OS s) {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A)
    {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hh : Held st OS s c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => StZ st H Cs OS s' ∧ FrameOK st H OS s' ⦄ :=
  WP.spec_mono (WP.spec_and (cnode.decode.cnode_stZ hH hO hW q hT hSt a hl c hc hh hx)
    (cnode.decode.cnode_fr hO hW q hT hSt.1.1 hF a hl c hc hx)) fun ⟨_, _, _⟩ ⟨h1, h2⟩ => ⟨h1, h2⟩

/-- **CNode Copy / Mint / Move / Mutate / Rotate at `decode_invocation`** of a CNode cap read from an `OS` slot keep
`StZ ∧ FrameOK`. -/
theorem syscall.decode_invocation.cnode_stZF {A : Type _} {ar : machine.Arch A} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s)
    (hSt : StZ st H Cs OS s) (hF : FrameOK st H OS s)
    (a : A) {lbl : U64} (len : U64) (slot : obj.Slot) (cap : capability.Cap) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hslot : slot ∈ OS) (hcap : obj.Slot.cap st slot s = ok cap)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      StZ st H Cs OS s' ∧ FrameOK st H OS s' ⦄ :=
  syscall.decode_invocation.cnodeG (P := fun s' => StZ st H Cs OS s' ∧ FrameOK st H OS s') ⟨hSt, hF⟩ a len slot
    cap blk call don fp buf extra hf
    (cnode.decode.cnode_stZF hH hO hW q hT hSt hF a hl cap (RootOK.of_slot hT hslot hcap)
      ⟨slot, hslot, okinj ((capA_eq s slot).symm.trans hcap)⟩ hx)

/-! ## The reset's heap shrink -/

/-- **A frame cap's range**, when it does not wrap (`UtInvA.reg`). -/
theorem frame_range {ptr r x3 x4 bits : U64} {size : capability.FrameSize} {x1 x2 : Bool}
    (hb : size.bits = ok bits)
    (hr : baseA (.Frame ptr size r false x1 x2 x3 x4) ≤ topA (.Frame ptr size r false x1 x2 x3 x4)) :
    baseA (.Frame ptr size r false x1 x2 x3 x4) = ptr.val ∧
      topA (.Frame ptr size r false x1 x2 x3 x4) = ptr.val + 2 ^ bits.val - 1 := by
  have hp : ptrA (.Frame ptr size r false x1 x2 x3 x4) = ptr := by
    have h := ptrA_eq (.Frame ptr size r false x1 x2 x3 x4); simp only [capability.Cap.ptr] at h; exact (okinj h).symm
  have hz : sizeA (.Frame ptr size r false x1 x2 x3 x4) = bits := by
    have h := sizeA_eq (.Frame ptr size r false x1 x2 x3 x4); simp only [objects.cap_size_bits] at h
    exact okinj (h.symm.trans hb)
  have h64 : bits.val < 30 + 1 := by
    cases size <;> simp only [capability.FrameSize.bits] at hb <;> rw [← okinj hb] <;> simp
  have hb' : baseA (.Frame ptr size r false x1 x2 x3 x4) = ptr.val := by unfold baseA; rw [hp]
  have hm := mskA_val (b := bits) (by omega)
  have h1 : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
  have h2 : 2 ^ bits.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  have ht : topA (.Frame ptr size r false x1 x2 x3 x4) = (ptr.val + (2 ^ bits.val - 1)) % 2 ^ 64 := by
    unfold topA; rw [hp, hz, wa_val, hm]
  refine ⟨hb', ?_⟩
  rw [hb', ht] at hr
  rw [ht]
  have hpv : ptr.val < 2 ^ 64 := ptr.hBounds
  by_cases hw : ptr.val + (2 ^ bits.val - 1) < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hw]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hr; omega

/-- **l4v `valid_untyped`** (Untyped_AI): every heap object meeting the region `[lo, hi)` lies inside it. -/
def RegionIn (H : Heap) (lo hi : Nat) : Prop :=
  ∀ q k, H q = some k → MeetsR lo hi q.val (q.val + 2 ^ k.bits) → lo ≤ q.val ∧ q.val + 2 ^ k.bits ≤ hi

/-- A frame range survives the drop of a region if every `.other` object containing it is kept. -/
theorem FrAt.drop {H : Heap} {ptr bits : U64} {R : U64 → Prop} (h : FrAt H ptr bits)
    (hD : ∀ b k, H b = some (.other k) → b.val ≤ ptr.val → ptr.val + 2 ^ bits.val ≤ b.val + 2 ^ k → ¬ R b) :
    FrAt (H.drop R) ptr bits := by
  obtain ⟨b, k, hb, h1, h2, h3⟩ := FrAt.def.1 h
  exact FrAt.def.2 ⟨b, k, Heap.drop_eq_some.2 ⟨hD b k hb h1 h2, hb⟩, h1, h2, h3⟩

/-- The converse: a frame range in the dropped heap lies in a kept object, so it is off the region. -/
theorem FrAt.undrop {H : Heap} {ptr bits : U64} {lo hi : Nat} (h : FrAt (H.drop (RegionD H lo hi)) ptr bits) :
    FrAt H ptr bits ∧ ¬ MeetsR lo hi ptr.val (ptr.val + 2 ^ bits.val) := by
  obtain ⟨b, k, hb, h1, h2, h3⟩ := FrAt.def.1 h
  obtain ⟨hn, hb'⟩ := Heap.drop_eq_some.1 hb
  refine ⟨FrAt.def.2 ⟨b, k, hb', h1, h2, h3⟩, fun hm => hn ?_⟩
  unfold RegionD
  rw [hb']
  simp only [Option.elim, HKind.bits]
  unfold MeetsR at hm ⊢
  omega

/-- **`FrameOK` over the dropped heap after the reset** (module docstring): the kept slots other than `u` keep their
caps, `u` holds an `Untyped`, `u` has no MDB children; `hRin` (l4v `valid_untyped`, `UtRV.rin`): every heap object
meeting the region lies in it, so the object containing a kept frame is kept. -/
theorem FrameOK.reset {s s' : S} (hF : FrameOK st H OS s) {par : U64 → Option U64} (hU : UtInvA st OS par s)
    {u p b i : U64} {d : Bool} (hu : u ∈ OS) (hcu : capA st s u = .Untyped p b i d) (hnd : ∀ y, ¬ Mdb.Desc par y u)
    (hRin : RegionIn H p.val (p.val + 2 ^ b.val))
    {OS' : Set U64} (hs : OS' ⊆ OS) {i' : U64} (hcu' : capA st s' u = .Untyped p b i' d)
    (hk : ∀ y ∈ OS', y ≠ u → capA st s' y = capA st s y) :
    FrameOK st (H.drop (RegionD H p.val (p.val + 2 ^ b.val))) OS' s' := by
  intro y hy ptr size rights x1 x2 x3 x4 hc bits hbits
  by_cases e : y = u
  · rw [e, hcu'] at hc; cases hc
  rw [hk y hy e] at hc
  have hq := hF y (hs hy) ptr size rights x1 x2 x3 x4 hc bits hbits
  have hf1 : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
  have hoff : ptr.val + 2 ^ bits.val ≤ p.val ∨ p.val + 2 ^ b.val ≤ ptr.val := by
    by_contra hmeet
    have hp : physA (capA st s y) = true := by
      have h := physA_eq (.Frame ptr size rights false x1 x2 x3 x4)
      simp only [objects.cap_is_physical] at h
      rw [hc]; exact (okinj h).symm
    obtain ⟨rb, rt, -⟩ := ut_rangeA (capA_ut_b hcu) (by
      have := hU.reg u hu (by rw [hcu]; exact physA_ut _ _ _ _); rwa [hcu] at this)
    obtain ⟨fb, ft⟩ := frame_range hbits (by have := hU.reg y (hs hy) hp; rwa [hc] at this)
    have hb1 : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow
    have hDj : ¬ DisjA (capA st s y) (capA st s u) := by unfold DisjA; rw [hcu, hc, rb, rt, fb, ft]; omega
    rcases hU.drange u hu p b i d hcu y (hs hy) e hp hDj with g | g
    · exact hnd y g
    · have := hU.anc y u g (by rw [hcu]; rfl)
      rw [hc] at this; simp [isUtA] at this
  refine FrAt.drop hq fun b0 k0 hb0 h1 h2 hD => ?_
  have hm : MeetsR p.val (p.val + 2 ^ b.val) b0.val (b0.val + 2 ^ k0) := by
    unfold RegionD at hD
    rw [hb0] at hD
    simpa [Option.elim, HKind.bits] using hD
  have hin := hRin b0 _ hb0 (by simpa [HKind.bits] using hm)
  simp only [HKind.bits] at hin
  omega

/-- **`FrameOK` over the dropped heap and `OffR` at the reset's start** (MdbVUS's `reset_start` form). -/
theorem FrameOK.reset_start {s : S} (hS : MdbST st OS s) (hF : FrameOK st H OS s) {u p b i : U64} {d : Bool}
    (hu : u ∈ OS) (hcu : capA st s u = .Untyped p b i d)
    (hnd : ∀ G par, TreeA st OS G par s → ∀ y, ¬ Mdb.Desc par y u)
    (hRin : RegionIn H p.val (p.val + 2 ^ b.val)) :
    FrameOK st (H.drop (RegionD H p.val (p.val + 2 ^ b.val))) (OffR p.val (p.val + 2 ^ b.val) OS) s := by
  obtain ⟨G, par, hM, -, -, -, -, hTr, hU⟩ := id hS
  exact hF.reset hU hu hcu (hnd G par ⟨hM, hTr, hU⟩) hRin OffR.sub hcu fun _ _ _ => rfl

end ST
end R
end W7

end

end Fl4ProofsA64.P1
