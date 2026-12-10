/-
P1 (aarch64, A64-P1 entry witnesses, Wave 16 slot 1): **`SlotTy` and `SysPlace` at the boot witness `w1`**, the shared base of every A64 P1 entry witness.

* **`MdbLk.links`**: generic. `MdbLk` and `NullLk` make every slot's `PREV` word and `NEXT` pointer a link (`LinkOK`): null `OS` slots by `NullLk`, the others by their chain
  (`head` / `chain` / `last`).
* **`W1Cap`** / **`capOf_w1`**: what `w1`'s caps are, by kind (no `Endpoint` / `Notification` / `Reply` / `IrqHandler` / `IoPort` / `Zombie`; the only `CNode` is the root CNode
  (13 bits at `RRb`), the only `Thread` the root TCB's). `W1Cap.capTy`: such a cap is `CapTy` (`DelCapOK` with the 5376 IRQ bound, `CapIn`).
* **`w1_slotTy`**: `SlotTy` at `w1` over its six slot classes (`w1_capS`).
* **`w1_sysPlace`**: `SysPlace` at `w1` for any extra-cap array whose non-null entries lie in `OS` and any invoked slot of `OS`
  (`WinOK` from `w1_heapWinA`).
Named premises: [P] `BootLay1`, `BootCanon` (for `w1_sysPlace`). No [J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryWit
import Fl4ProofsA64.P3.Stage3BootA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

section generic
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {OS : Set U64} {G : List (List U64)} {s : S}

/-- **Every slot of `OS` has link words that are links**: null slots by `NullLk`, the rest by their `MdbLk` chain. -/
theorem MdbLk.links (M : MdbLk st OS G s) (N : NullLk st OS s) {x : U64} (hx : x ∈ OS) :
    LinkOK OS (L.mem s (wa x 16#u64)) ∧ LinkOK OS (NxA st s x) := by
  by_cases hn : capA st s x = .Null
  · obtain ⟨a, b⟩ := N x hx hn
    exact ⟨Or.inl a, Or.inl b⟩
  have hm := (M.members x).2 ⟨hx, hn⟩
  obtain ⟨ch, hch, hxc⟩ := List.mem_flatten.1 hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hxc
  have inOS : ∀ y ∈ ch, y ∈ OS := fun y hy => ((M.members y).1 (List.mem_flatten.2 ⟨ch, hch, hy⟩)).1
  have hlt : i < ch.length := (List.getElem?_eq_some_iff.1 hi).1
  constructor
  · cases i with
    | zero =>
      left
      refine M.head ch hch x ?_
      cases ch with
      | nil => simp at hi
      | cons a t => simp at hi; simp [hi]
    | succ j =>
      right
      have hj : j < ch.length := by omega
      have e1 : ch[j]? = some ch[j] := List.getElem?_eq_getElem hj
      exact (M.chain ch hch j _ x e1 hi).2 ▸ inOS _ (List.getElem_mem hj)
  · rcases hb : ch[i + 1]? with _ | b
    · left
      have hl : ch.length ≤ i + 1 := List.getElem?_eq_none_iff.1 hb
      have hi' : i = ch.length - 1 := by omega
      refine M.last ch hch x ?_
      rw [List.getLast?_eq_getElem?, ← hi']
      exact hi
    · right
      have := (M.chain ch hch i x b hi hb).1
      rw [this]
      exact inOS b (List.mem_of_getElem? hb)

end generic

namespace BootWit

noncomputable section

/-- **What `w1`'s caps are** (module docstring). -/
structure W1Cap (c : capability.Cap) : Prop where
  ep : ∀ p b x y z w, c ≠ .Endpoint p b x y z w
  nt : ∀ p b x y, c ≠ .Notification p b x y
  rp : ∀ p g, c ≠ .Reply p g
  irq : ∀ i, c ≠ .IrqHandler i
  iop : ∀ f l o, c ≠ .IoPort f l o
  cn : ∀ p r g b, c = .CNode p r g b → p = bwv RRb ∧ r = 13#u64
  zb : ∀ p t n, c ≠ .Zombie p t n
  th : ∀ p, c = .Thread p → p = bwv RTb

/-- `W1Cap` of a concrete cap. -/
macro "wcap" : tactic => `(tactic|
  (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> (try intro _) <;>
    first
    | (cases ‹_ = _›; done)
    | (cases ‹_ = _›; exact ⟨rfl, rfl⟩)
    | (cases ‹_ = _›; rfl)))

theorem W1Cap.null : W1Cap .Null := by wcap

theorem capOf_w1 (nc i : Nat) : W1Cap (capOf nc i) := by
  unfold capOf
  by_cases h1 : i < 16
  · rw [slotC_lo h1]; interval_cases i <;> wcap
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]; wcap
  rw [slotC_hi (by omega)]
  generalize i - (16 + nc) = k
  by_cases h3 : k < 37
  · interval_cases k <;> wcap
  · rw [tailC_big (by omega)]; wcap

theorem bufC_w1 : W1Cap bufC := by wcap

theorem rr_slot {kb ib : U64} {nc : Nat} {i : U64} (hi : i.val < 8192) : slotIdx (bwv RRb) i ∈ w1OS kb ib nc := by
  have hv : (slotIdx (bwv RRb) i).val = RRb + 32 * i.val := slotIdx_valG (by rw [vRR]; omega)
  exact Or.inr ⟨i.val, hi, hv⟩

theorem rr_slot0 {kb ib : U64} {nc : Nat} : bwv RRb ∈ w1OS kb ib nc :=
  Or.inr ⟨0, by norm_num, by rw [vRR]⟩

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

/-- **A `W1Cap` cap is `CapTy`** (module docstring). -/
theorem W1Cap.capTy {c : capability.Cap} (W : W1Cap c) :
    CapTy (w1H kb ib nc).tcbs (w1H kb ib nc).omega (w1H kb ib nc).frame (w1H kb ib nc) (w1H kb ib nc).replies
      (w1H kb ib nc).ntfns (w1OS kb ib nc) c := by
  have hO := w1_osOK P
  have cnIn : ∀ p r g b, c = .CNode p r g b → ∀ i : U64, i.val < 2 ^ (r.val % 64) → slotIdx p i ∈ w1OS kb ib nc := by
    intro p r g b h i hi
    obtain ⟨rfl, rfl⟩ := W.cn p r g b h
    have hi' : i.val < 8192 := by
      have e : (13#u64 : U64).val = 13 := by simp
      rw [e] at hi; norm_num at hi; omega
    exact rr_slot hi'
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p b x y z w h; exact absurd h (W.ep p b x y z w)
  · intro p b x y h; exact absurd h (W.nt p b x y)
  · intro p g h; exact absurd h (W.rp p g)
  · intro i h; exact absurd h (W.irq i)
  · intro f l o h; exact absurd h (W.iop f l o)
  · intro p r g b h
    refine ⟨?_, fun i hi => hO.slot _ (cnIn p r g b h i hi)⟩
    obtain ⟨rfl, -⟩ := W.cn p r g b h
    exact hO.slot _ rr_slot0
  · intro p t n h; exact absurd h (W.zb p t n)
  · intro p h; rw [W.th p h]; exact w1_rtT
  · exact cnIn
  · intro p t n h; exact absurd h (W.zb p t n)

/-- **`w1`'s caps are `W1Cap`**, by slot class. -/
theorem w1_capW {x : U64} (hx : x ∈ w1OS kb ib nc) :
    W1Cap (capA bst (w1S kb ib nc r now mt sl uw) x) := by
  rcases w1_capS (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with
    h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h]
  · exact W1Cap.null
  · exact capOf_w1 nc i
  · exact capOf_w1 nc 2
  · exact capOf_w1 nc 3
  · exact bufC_w1
  · exact W1Cap.null

/-- **`SlotTy` at `w1`** (module docstring). -/
theorem w1_slotTy :
    SlotTy bst (w1H kb ib nc).tcbs (w1H kb ib nc).omega (w1H kb ib nc).frame (w1H kb ib nc) (w1H kb ib nc).replies
      (w1H kb ib nc).ntfns (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw) := by
  intro x hx
  have hl := MdbLk.links (w1_mdbLk P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw))
    (w1_nullLk P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)) hx
  refine ⟨fun c hc => ?_, hl.1, fun n hn => ?_⟩
  · rw [CapRt.decode_eq] at hc
    have e : c = capA bst (w1S kb ib nc r now mt sl uw) x := (okinj hc).symm
    rw [e]
    exact (w1_capW P hx).capTy P
  · rw [sext48_eq] at hn
    rw [← okinj hn]
    exact hl.2

/-- **A root CNode slot is a `CapSlotW` slot** (its words are `Ω` words of the root CNode's `other` object). -/
theorem rr_capSlotW {x : U64} {i : Nat} (hi : i < 8192) (hx : x.val = RRb + 32 * i) :
    CapSlotW (w1H kb ib nc).tcbs (w1H kb ib nc).omega (w1H kb ib nc).frame x := by
  have hH := w1H_ok P
  refine ⟨show x.val % 8 = 0 by omega, fun o ho h8 => Or.inr ?_⟩
  have hv : (wa x o).val = x.val + o.val := wadd_val (by omega)
  exact HeapOK.otherW hH (w1H_cn (q := bwv RRb) vRR)
    (show (wa x o).val % 8 = 0 by rw [hv]; omega) (by rw [hv, vRR]; omega)
    (by rw [hv, vRR, bw_two18]; omega)

/-- **`SysPlace` at `w1`** (module docstring): any extra-cap array with non-null entries in `OS`, any invoked `CapSlotW` slot of `OS`.
[P] `hk` / `hi`: the boot objects lie below `PPTR_BASE + 2^44` (`w1_heapWinA`'s; `bootCanon_ex` satisfies them). -/
theorem w1_sysPlace (Q : BootCanon kb ib nc) (hk : kb.val + 788736 ≤ layout.PPTR_BASE.val + 2 ^ 44)
    (hi : ib.val + nc * 8192 ≤ layout.PPTR_BASE.val + 2 ^ 44)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ w1OS kb ib nc) (hs : slot ∈ w1OS kb ib nc)
    (hsw : CapSlotW (w1H kb ib nc).tcbs (w1H kb ib nc).omega (w1H kb ib nc).frame slot) :
    SysPlace bst (w1H kb ib nc) (bootCs nc) (w1H kb ib nc).frame (w1H kb ib nc).replies (w1H kb ib nc).ntfns
      (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw) extra slot where
  heap := w1H_ok P
  os := w1_osOK P
  win := by
    have e1 := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
    have e2 := Fl4ProofsA64.P0.Consts.layout.PPTR_TOP.val_eq
    have h := Fl4ProofsA64.P3.w1_heapWinA P Q hk hi
    refine WinOK.ofHeap fun p k hp => ?_
    obtain ⟨h1, h2⟩ := h p k hp
    exact ⟨h1, le_trans h2 (by rw [e2, e1]; norm_num)⟩
  ty := w1_slotTy P
  core0 := by show (0#u64 : U64).val < nc; simpa using P.w0.nc0
  ext := hext
  src := hs
  slotw := hsw
  wu := w1_wuApart P

/-- **`SysPlace` at `w1` for the concrete call**: no extra caps, the root CNode's slot 0 invoked. -/
theorem w1_sysPlace0 (Q : BootCanon kb ib nc) (hk : kb.val + 788736 ≤ layout.PPTR_BASE.val + 2 ^ 44)
    (hi : ib.val + nc * 8192 ≤ layout.PPTR_BASE.val + 2 ^ 44) :
    SysPlace bst (w1H kb ib nc) (bootCs nc) (w1H kb ib nc).frame (w1H kb ib nc).replies (w1H kb ib nc).ntfns
      (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw) (Aeneas.Std.Array.repeat 3#usize (0#u64 : obj.Slot)) (bwv RRb) :=
  w1_sysPlace P Q hk hi (fun x hx hne => absurd (by simpa [Aeneas.Std.Array.repeat] using hx) hne) rr_slot0
    (rr_capSlotW P (i := 0) (by norm_num) (by rw [vRR]))

end

end BootWit

end Fl4ProofsA64.P1.W7.R.ST
