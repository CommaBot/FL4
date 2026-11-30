/-
P3 (aarch64, A64-P3 S3 gen 5, ruling 11:09Z step 2): **the joint `cap_move` leaf: FL4's `cdt::move_cap` refines
l4v `cap_move`** (CSpace_A, nondeterministic spec, `Z = Unit`) between two CNode slots of the typed heap, with the
whole `JAtZAX` carried — the twin of x86's `P3/MoveRefine` (`move_refines`, `CdtRel.move`), on `EmptyA`'s slot and
spec machinery and `SlotJA`'s frame.

* **Bit 48 exactly** (A64 P1's `cdt.move_cap.rvb` gives only "set ⇒ set"): `nf_bitsRA`, `set_nf_rvE` (the word
  `set_next_flags` writes has bit 48 = its `revocable` argument), (gen 6, ruling 11:49Z q2) **`BitKA`** /
  **`linkBitA`** (the one shared helper: a null-skipped `set_next` / `set_prev` of an `OS` slot keeps every `OS`
  slot's bit; used by `move_cap`, `swap` (SwapA) and `insert_with_cap` (InsertA)), **`moveCap_bitA`**
  (`move_cap.rvb`'s walk with `dest`'s bit equal to the source's and the source's cleared; gen 6: its two link
  writes through `linkBitA`).
* **`moveCap_osA`**: `move_cap`'s write set, `OS` slot words (A64 P1's slot primitives' `capw`, as `emptySlot_osA`).
* Spec side: `setCnA` (a CNode slot replaced, `setCap_cnode_memA`'s outcome), `moveFinA` / **`capMove_memA`** (an
  outcome of `cap_move`, x86 `capMove_eq`), `SpecSlotA.trans` / `.fin`.
* **`StateRelA.of_kheap`**, the mixed memory `mixA` (the source's cap words from before, the rest after) with
  `slot_ne8` (two slots' cap words are apart), so `StateRelA.setCn` runs twice (x86 `StateRel.update_cnode_slot`
  twice in `move_refines`).
* **`CdtRelA.moveA`** (x86 `CdtRel.move`): the spec's CDT after `cap_move` against the ghost renamed by the
  transposition of the two slots (`Mdb.conjPar`, A64 P1's `cdt.move_cap.tree`).
* **`cap_move_refinesA`** (x86 `move_refines`): from `StateRelA`, `CdtRelA`, `PlaceA` and A64 P1's `TreeA` at `OS`
  (as `empty_slot_refinesA`), a non-null source, a null canonical destination and a related, encodable, non-null new
  cap alike the source's, ∃ outcome of `cap_move` with `StateRelA`, `CdtRelA` and P1's tree at the renamed ghost
  `mvGA`, a slot-only spec step, and every slot null, unchanged or the new cap.
* **`cap_move_jA`**: at `JEntA`, the whole `JAtZAX` across it (`JAtZAX.of_slotWrites`, `footN_offA`), given the new
  cap names counted objects (`CapObjOkA`, from the source cap at the call site).

Not here: TCB slots (ruling item 4). Named premise: none (gen 7: `SlotApA` is `JEntA.ap`, no longer a premise; `CdtRelA.prev` kept, gen 7).
-/
import Fl4ProofsA64.P3.SlotJA
import Fl4ProofsA64.P1.MdbTreeK
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Bit 48 exactly -/

theorem nf_bitsRA (w n r f M P R : U64) (hP : P &&& R = 0#u64) (hf : f &&& R = 0#u64) (hM : ~~~M &&& R = 0#u64) :
    ((((w &&& ~~~M) ||| (n &&& P)) ||| r) ||| f) &&& R = r &&& R := by
  rw [UScalar.eq_equiv_bv_eq] at hP hf hM ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i
  have h1 := congrArg (fun x => BitVec.getLsbD x i) hP
  have h2 := congrArg (fun x => BitVec.getLsbD x i) hf
  have h3 := congrArg (fun x => BitVec.getLsbD x i) hM
  simp only [UScalar.bv_and, UScalar.bv_or, UScalar.bv_not, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not] at h1 h2 h3 ⊢
  revert h1 h2 h3
  cases w.bv.getLsbD i <;> cases n.bv.getLsbD i <;> cases r.bv.getLsbD i <;> cases f.bv.getLsbD i <;>
    cases M.bv.getLsbD i <;> cases P.bv.getLsbD i <;> cases R.bv.getLsbD i <;> (try simp) <;> omega

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`set_next_flags` writes bit 48 = `revocable`.** -/
theorem set_nf_rvE (s : S) (x n : U64) (r f : Bool) :
    obj.Slot.set_next_flags st x s n r f ⦃ s' => ∃ w, s' = L.wr s (wa x 24#u64) w ∧
      w &&& RVB = (if r then RVB else 0#u64) ⦄ := by
  unfold obj.Slot.set_next_flags obj.Slot.next_word
  simp only [lift, bind_ok, cte_next, L.read_eq, fb_val, rvb_val]
  cases r <;> cases f <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, L.write_eq, WP.spec_ok] <;>
    (refine ⟨_, rfl, ?_⟩; rw [nf_bitsRA] <;> first | rfl | (unfold obj.MDB_PTR_MASK; rfl))

/-- A `NEXT` word's bit 48 as `revA`, from the exact bit. -/
theorem revA_of_bit {m m' : U64 → U64} {a b : U64}
    (h : m' (wa a 24#u64) &&& RVB = if ((m (wa b 24#u64) &&& RVB) != 0#u64) then RVB else 0#u64) :
    revA m' a = revA m b := by
  have e : (281474976710656#u64 : U64) = RVB := rfl
  unfold revA; rw [e, h]
  generalize ((m (wa b 24#u64) &&& RVB) != 0#u64) = c
  cases c <;> rfl

theorem revA_of_zero {m : U64 → U64} {a : U64} (h : m (wa a 24#u64) &&& RVB = 0#u64) : revA m a = false := by
  have e : (281474976710656#u64 : U64) = RVB := rfl
  unfold revA; rw [e, h]; rfl

theorem revA_of_keep {m m' : U64 → U64} {a : U64} (h : m' (wa a 24#u64) &&& RVB = m (wa a 24#u64) &&& RVB) :
    revA m' a = revA m a := by
  have e : (281474976710656#u64 : U64) = RVB := rfl
  unfold revA; rw [e, h]

variable {T Ω Sg OS : Set U64}

variable (st) in
/-- (gen 6) Bit 48 of every `OS` slot's `NEXT` word agrees between `s` and `s'`. -/
def BitKA (OS : Set U64) (s s' : S) : Prop :=
  ∀ y ∈ OS, L.mem s' (wa y 24#u64) &&& RVB = L.mem s (wa y 24#u64) &&& RVB

/-- (gen 6) **The shared bit-48 helper** (ruling 11:49Z q2, for `move_cap`, `swap` and `insert_with_cap`): a link
write skipped on a null link — `set_next` of an `OS` slot (pointer bits only, `bit_next`) or `set_prev` (the `PREV`
word, `w24_wr16`) — keeps bit 48 of every `OS` slot. With `set_nf_rvE` (the written slot's bit exactly) and
`w24_wr24` (another slot's `NEXT` write), it gives the exact bit-48 walks on the P3 side. -/
theorem linkBitA (hO : OSOK T Ω Sg OS) (s : S) {q : Prop} [Decidable q] {p x : U64} (hp : ¬ q → p ∈ OS)
    {f : S → Result S}
    (hf : f = (fun s => obj.Slot.set_next st p s x) ∨ f = (fun s => obj.Slot.set_prev st p s x)) :
    (if q then ok s else f s) ⦃ s' => BitKA st OS s s' ⦄ := by
  by_cases h : q
  · rw [if_pos h]; exact (WP.spec_ok _).2 fun _ _ => rfl
  · rw [if_neg h]
    rcases hf with rfl | rfl
    · dsimp only; rw [set_next_eq, WP.spec_ok]; exact fun y hy => bit_next hO s (hp h) hy x
    · dsimp only; rw [set_prev_eq, WP.spec_ok]; exact fun y hy => by rw [w24_wr16 hO s (hp h) hy]

set_option maxHeartbeats 2000000 in
/-- **`move_cap` and bit 48, exactly** (A64 P1's `cdt.move_cap.rvb` walk, `set_nf_rvE` for `set_nf_rv`): every slot
but the two keeps its bit, `dest` gets the source's, the source's is clear. -/
theorem moveCap_bitA (hO : OSOK T Ω Sg OS) {s : S} {src dest : U64} {nc : capability.Cap}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest) (hw : CapRt.EncWf nc)
    (hpP : L.mem s (wa src 16#u64) ≠ 0#u64 → L.mem s (wa src 16#u64) ∈ OS)
    (hnN : NxA st s src ≠ 0#u64 → NxA st s src ∈ OS) :
    cdt.move_cap st s nc src dest ⦃ s' =>
      (∀ y ∈ OS, y ≠ src → y ≠ dest → L.mem s' (wa y 24#u64) &&& RVB = L.mem s (wa y 24#u64) &&& RVB) ∧
      L.mem s' (wa dest 24#u64) &&& RVB =
        (if ((L.mem s (wa src 24#u64) &&& RVB) != 0#u64) then RVB else 0#u64) ∧
      L.mem s' (wa src 24#u64) &&& RVB = 0#u64 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.move_cap
  rw [slot_prev_eq s src, bind_ok, next_eq, bind_ok, revocable_eqA, bind_ok]
  refine WP.spec_bind (P0.obj.Slot.first_badged.p0 st src s hS) fun f1 _ => ?_
  obtain ⟨w0, w1, he, -⟩ := CapRt.decode_encode nc hw
  rw [set_cap_eq he, bind_ok]
  have K1 : ∀ y ∈ OS, L.mem (L.wr (L.wr s dest w0) (wa dest 8#u64) w1) (wa y 24#u64) = L.mem s (wa y 24#u64) :=
    fun y hy => (set_cap_links hO hd y hy).2
  generalize L.wr (L.wr s dest w0) (wa dest 8#u64) w1 = s1 at K1 ⊢
  rw [set_prev_eq, bind_ok]
  have K2 : ∀ y ∈ OS, L.mem (L.wr s1 (wa dest 16#u64) (L.mem s (wa src 16#u64))) (wa y 24#u64) =
      L.mem s (wa y 24#u64) := fun y hy => (w24_wr16 hO s1 hd hy _).trans (K1 y hy)
  generalize L.wr s1 (wa dest 16#u64) (L.mem s (wa src 16#u64)) = s2 at K2 ⊢
  refine WP.spec_bind (set_nf_rvE s2 dest _ _ f1) ?_
  rintro s3 ⟨w3, rfl, hw3⟩
  have K3 : ∀ y ∈ OS, y ≠ dest → L.mem (L.wr s2 (wa dest 24#u64) w3) (wa y 24#u64) = L.mem s (wa y 24#u64) :=
    fun y hy e => (w24_wr24 hO s2 hd hy e w3).trans (K2 y hy)
  have D3 : L.mem (L.wr s2 (wa dest 24#u64) w3) (wa dest 24#u64) &&& RVB =
      (if ((L.mem s (wa src 24#u64) &&& RVB) != 0#u64) then RVB else 0#u64) := by
    rw [w24_self hO s2 hd]; exact hw3
  generalize L.wr s2 (wa dest 24#u64) w3 = s3 at K3 D3 ⊢
  rw [clear_eq, bind_ok]
  have K4 : ∀ y ∈ OS, y ≠ src → L.mem (L.wr (L.wr (L.wr (L.wr s3 src 0#u64) (wa src 8#u64) 0#u64)
      (wa src 16#u64) 0#u64) (wa src 24#u64) 0#u64) (wa y 24#u64) = L.mem s3 (wa y 24#u64) := fun y hy e => by
    rw [w24_wr24 hO _ hsrc hy e, w24_wr16 hO _ hsrc hy, (set_cap_links hO hsrc y hy).2]
  have Z4 : L.mem (L.wr (L.wr (L.wr (L.wr s3 src 0#u64) (wa src 8#u64) 0#u64)
      (wa src 16#u64) 0#u64) (wa src 24#u64) 0#u64) (wa src 24#u64) = 0#u64 := w24_self hO _ hsrc _
  generalize L.wr (L.wr (L.wr (L.wr s3 src 0#u64) (wa src 8#u64) 0#u64) (wa src 16#u64) 0#u64)
    (wa src 24#u64) 0#u64 = s4 at K4 Z4 ⊢
  simp only [obj.Slot.is_null, bind_ok]
  refine WP.spec_bind (linkBitA hO s4 (p := L.mem s (wa src 16#u64)) (x := dest) ?_ (Or.inl rfl))
    fun s5 h5 => ?_
  · exact fun h => hpP (by simpa using h)
  refine WP.spec_mono (linkBitA hO s5 (p := NxA st s src) (x := dest) ?_ (Or.inr rfl)) fun s6 h6 => ?_
  · exact fun h => hnN (by simpa using h)
  exact ⟨fun y hy e1 e2 => by rw [h6 y hy, h5 y hy, K4 y hy e1, K3 y hy e2],
    by rw [h6 dest hd, h5 dest hd, K4 dest hd hsd.symm]; exact D3,
    by rw [h6 src hsrc, h5 src hsrc, Z4]; rfl⟩

set_option maxHeartbeats 1000000 in
/-- **`move_cap`'s write set** (module docstring): `OS` slot words or TCB slot words. -/
theorem moveCap_osA (hO : OSOK T Ω Sg OS) {s : S} {src dest : U64} {nc : capability.Cap}
    (hsrc : src ∈ OS) (hd : dest ∈ OS)
    (hpP : L.mem s (wa src 16#u64) ≠ 0#u64 → L.mem s (wa src 16#u64) ∈ OS)
    (hnN : NxA st s src ≠ 0#u64 → NxA st s src ∈ OS) :
    cdt.move_cap st s nc src dest ⦃ s' => WritesIn st s s' (W7.CapW T {b | InOS OS b} ∅) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.move_cap
  rw [slot_prev_eq s src, bind_ok, next_eq, bind_ok, revocable_eqA, bind_ok]
  refine WP.spec_bind (P0.obj.Slot.first_badged.p0 st src s hS) fun f1 _ => ?_
  refine WP.spec_bind (W7.obj.Slot.set_cap.capw (osw hO hd)) fun s1 w1 => ?_
  refine WP.spec_bind (W7.obj.Slot.set_prev.capw (osw hO hd)) fun s2 w2 => ?_
  refine WP.spec_bind (W7.obj.Slot.set_next_flags.capw (osw hO hd)) fun s3 w3 => ?_
  refine WP.spec_bind (W7.obj.Slot.clear.capw (osw hO hsrc)) fun s4 w4 => ?_
  have h4 := ((w1.trans1 w2).trans1 w3).trans1 w4
  simp only [obj.Slot.is_null, bind_ok]
  refine WP.spec_bind (Pₘ := fun s5 => WritesIn st s s5 (W7.CapW T {b | InOS OS b} ∅)) ?_ fun s5 h5 => ?_
  · split
    · exact (WP.spec_ok _).2 h4
    · rename_i hp0
      exact WP.spec_mono (W7.obj.Slot.set_next.capw (osw hO (hpP (by simpa using hp0)))) fun _ w => h4.trans1 w
  split
  · exact (WP.spec_ok _).2 h5
  · rename_i hn0
    exact WP.spec_mono (W7.obj.Slot.set_prev.capw (osw hO (hnN (by simpa using hn0)))) fun _ w => h5.trans1 w

end

/-! ## The spec's outcome -/

/-- A CNode slot replaced (`setCap_cnode_memA`'s outcome). -/
def setCnA (σ : State Unit) (p : ObjRef) (r : Nat) (cs : CnodeContents) (idx : List Bool) (a : Cap) : State Unit :=
  { σ with kheap := Function.update σ.kheap p (some (.cnode r (Function.update cs idx (some a)))) }

/-- The state after `cap_move`'s two `set_cap`s: its CDT and original-cap updates (x86 `capMove_eq`'s state). -/
def moveFinA (σ : State Unit) (src dst : CslotPtr) : State Unit :=
  { σ with
    cdt := fun r => if Function.update (Function.update σ.cdt dst (σ.cdt src)) src none r = some src then some dst
      else Function.update (Function.update σ.cdt dst (σ.cdt src)) src none r
    isOriginalCap := Function.update (Function.update σ.isOriginalCap dst (σ.isOriginalCap src)) src false }

/-- **An outcome of `cap_move`** (x86 `capMove_eq`, as a membership). -/
theorem capMove_memA {σ σ1 σ2 : State Unit} {a : Cap} {src dst : CslotPtr}
    (h1 : ((), σ1) ∈ (setCap (Z := Unit) a dst σ).1) (h2 : ((), σ2) ∈ (setCap (Z := Unit) .nullCap src σ1).1) :
    ((), moveFinA σ2 src dst) ∈ (capMove (Z := Unit) a src dst σ).1 := by
  unfold capMove
  refine mem_bindA.2 ⟨((), σ1), h1, ?_⟩
  refine mem_bindA.2 ⟨((), σ2), h2, ?_⟩
  refine mem_bindA.2 ⟨(σ2.cdt src, σ2), rfl, ?_⟩
  refine mem_bindA.2 ⟨(σ2.cdt dst, σ2), rfl, ?_⟩
  refine mem_bindA.2 ⟨(σ2.cdt, σ2), rfl, ?_⟩
  refine mem_bindA.2 ⟨(σ2.cdt src, σ2), rfl, ?_⟩
  refine mem_bindA.2 ⟨(_, σ2), rfl, ?_⟩
  refine mem_bindA.2 ⟨((), _), mem_bindA.2 ⟨(σ2, σ2), rfl, rfl⟩, ?_⟩
  refine mem_bindA.2 ⟨((), _), doExtendedOp_memA _ _, ?_⟩
  refine mem_bindA.2 ⟨(_, _), rfl, ?_⟩
  refine mem_bindA.2 ⟨((), _), mem_bindA.2 ⟨(_, _), rfl, rfl⟩, ?_⟩
  exact mem_bindA.2 ⟨(_, _), rfl, rfl⟩

theorem SpecGlobA.trans {σ1 σ2 σ3 : State Unit} (h1 : SpecGlobA σ1 σ2) (h2 : SpecGlobA σ2 σ3) : SpecGlobA σ1 σ3 :=
  ⟨h2.cur.trans h1.cur, h2.idle.trans h1.idle, h2.csc.trans h1.csc, h2.act.trans h1.act, h2.time.trans h1.time,
    h2.irqS.trans h1.irqS, h2.irqN.trans h1.irqN, h2.rq.trans h1.rq, h2.rls.trans h1.rls, h2.cons.trans h1.cons,
    h2.repr.trans h1.repr, h2.dom.trans h1.dom, h2.domT.trans h1.domT⟩

/-- Slot-only spec steps compose. -/
theorem SpecSlotA.trans {σ1 σ2 σ3 : State Unit} (h1 : SpecSlotA σ1 σ2) (h2 : SpecSlotA σ2 σ3) : SpecSlotA σ1 σ3 := by
  refine ⟨h1.toSpecGlobA.trans h2.toSpecGlobA, fun p => ?_⟩
  rcases h2.kh p with e2 | ⟨r, c1, c2, e1', e2'⟩ <;> rcases h1.kh p with e1 | ⟨r', c0, c1', f1, f2⟩
  · exact Or.inl (e2.trans e1)
  · exact Or.inr ⟨r', c0, c1', f1, e2.trans f2⟩
  · exact Or.inr ⟨r, c1, c2, e1.symm.trans e1', e2'⟩
  · rw [f2] at e1'
    have h : r' = r := by injection e1' with h; injection h
    subst h
    exact Or.inr ⟨_, c0, c2, f1, e2'⟩

theorem SpecSlotA.ofSetCnA {σ : State Unit} {p : ObjRef} {r : Nat} {cs : CnodeContents} (idx : List Bool) (a : Cap)
    (hk : σ.kheap p = some (.cnode r cs)) : SpecSlotA σ (setCnA σ p r cs idx a) :=
  SpecSlotA.setCn hk rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SpecSlotA.fin (σ : State Unit) (src dst : CslotPtr) : SpecSlotA σ (moveFinA σ src dst) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => Or.inl rfl⟩

/-! ## Two slots updated -/

theorem StateRelA.of_kheap {th : TypedHeapA} {mem : U64 → U64} {σ σ' : State Unit} (h : StateRelA th mem σ)
    (hk : σ'.kheap = σ.kheap) : StateRelA th mem σ' where
  cnode p r hp := by rw [hk]; exact h.cnode p r hp
  tcb t ht := by rw [hk]; exact h.tcb t ht

/-- The cap words of `x` from `m`, every other word from `m'`. -/
def mixA (m m' : U64 → U64) (x : U64) : U64 → U64 := fun w => if w = x ∨ w = wa x 8#u64 then m w else m' w

theorem capAt_mixA_self (m m' : U64 → U64) (x : U64) : capAtA (mixA m m' x) x = capAtA m x := by
  unfold capAtA mixA; simp

theorem capAt_mixA_other (m m' : U64 → U64) {x y : U64}
    (h : y ≠ x ∧ y ≠ wa x 8#u64 ∧ wa y 8#u64 ≠ x ∧ wa y 8#u64 ≠ wa x 8#u64) :
    capAtA (mixA m m' x) y = capAtA m' y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold capAtA mixA; simp [h1, h2, h3, h4]

/-- A slot of a placed `th` is 32-aligned and does not wrap. -/
theorem IsSlotA.al32 {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {y : U64} (h : IsSlotA th y) :
    y.val % 32 = 0 ∧ y.val + 32 ≤ 2 ^ 64 := by
  obtain ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := h
  · have hf := hP.fit p _ hr
    have ha := hP.align p _ hr
    rw [cnode_size] at hf ha
    have hi' : 32 * (i + 1) ≤ 32 * 2 ^ r := by
      have : i + 1 ≤ 2 ^ r := hi; omega
    rw [slotAddrA_valN (by omega)]
    have : p.val % 32 = 0 := by
      have h32 : 32 ∣ 32 * 2 ^ r := ⟨2 ^ r, rfl⟩
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h32 (Nat.dvd_of_mod_eq_zero ha))
    omega
  · have hf := hP.fit p _ ht
    have ha := hP.align p _ ht
    simp only [ObjKindA.size] at hf ha
    unfold tcbSlotsA at hi
    rw [slotAddrA_valN (by omega)]
    omega

/-- **Two distinct slots' cap words are apart.** -/
theorem slot_ne8 {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {x y : U64} (hx : IsSlotA th x)
    (hy : IsSlotA th y) (hne : y ≠ x) : y ≠ x ∧ y ≠ wa x 8#u64 ∧ wa y 8#u64 ≠ x ∧ wa y 8#u64 ≠ wa x 8#u64 := by
  obtain ⟨ax, fx⟩ := hx.al32 hP
  obtain ⟨ay, fy⟩ := hy.al32 hP
  have vx : (wa x 8#u64).val = x.val + 8 := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by simp; omega)
  have vy : (wa y 8#u64).val = y.val + 8 := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by simp; omega)
  have hv : y.val ≠ x.val := fun e => hne (UScalar.eq_of_val_eq e)
  refine ⟨hne, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := congrArg UScalar.val e; rw [vx] at this; omega
  · have := congrArg UScalar.val e; rw [vy] at this; omega
  · have := congrArg UScalar.val e; rw [vx, vy] at this; omega

/-! ## The CDT after `cap_move` -/

section cdt
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxHeartbeats 1000000 in
/-- **The spec's CDT after `cap_move`** against the ghost renamed by the transposition (x86 `CdtRel.move`). -/
theorem CdtRelA.moveA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {s s' : S} {σ σ' : State Unit}
    {G : MdbGhostA} (hC : CdtRelA st th s σ G) {chains' : List (List U64)} {srcSl destSl : CslotPtr}
    (hs : AbsSlotA th srcSl) (hd : AbsSlotA th destSl) (hsrcm : cslotAddrA srcSl ∈ G.chains.flatten)
    (hdestm : cslotAddrA destSl ∉ G.chains.flatten)
    (htr : TreeA st {a | IsSlotA th a} chains'
      (Fl4Proofs.P3.Mdb.conjPar (Equiv.swap (cslotAddrA destSl) (cslotAddrA srcSl)) G.par) s')
    (hcdt : σ'.cdt = fun r =>
      if Function.update (Function.update σ.cdt destSl (σ.cdt srcSl)) srcSl none r = some srcSl then some destSl
      else Function.update (Function.update σ.cdt destSl (σ.cdt srcSl)) srcSl none r)
    (hio : σ'.isOriginalCap =
      Function.update (Function.update σ.isOriginalCap destSl (σ.isOriginalCap srcSl)) srcSl false)
    (hrev : ∀ sl, AbsSlotA th sl → revA (L.mem s') (cslotAddrA sl) = if sl = destSl then
      revA (L.mem s) (cslotAddrA srcSl) else if sl = srcSl then false else revA (L.mem s) (cslotAddrA sl)) :
    CdtRelA st th s' σ'
      ⟨chains', Fl4Proofs.P3.Mdb.conjPar (Equiv.swap (cslotAddrA destSl) (cslotAddrA srcSl)) G.par⟩ := by
  have hsw : Equiv.swap (cslotAddrA destSl) (cslotAddrA srcSl) = Equiv.swap (cslotAddrA srcSl) (cslotAddrA destSl) :=
    Equiv.swap_comm _ _
  rw [hsw] at htr ⊢
  have hne : srcSl ≠ destSl := by rintro rfl; exact hdestm hsrcm
  have hAne : cslotAddrA srcSl ≠ cslotAddrA destSl := fun h => hne (cslotAddrA_inj hP hs hd h)
  have hpd : G.par (cslotAddrA destSl) = none := by
    cases h : G.par (cslotAddrA destSl) with
    | none => rfl
    | some b => exact absurd (hC.tree.tree.par_mem _ _ h).1 hdestm
  have hnpd : ∀ z, G.par z ≠ some (cslotAddrA destSl) := fun z h => hdestm (hC.tree.tree.par_mem _ _ h).2
  have hnc : ∀ sl, σ.cdt sl ≠ some destSl := by
    intro sl h
    have hsl := (hC.cdt_slot sl _ h).1
    have := hC.cdt sl hsl; rw [h] at this
    exact hnpd _ (by simpa using this.symm)
  have hss : σ.cdt srcSl ≠ some srcSl := by
    intro h; have := hC.cdt srcSl hs; rw [h] at this
    exact hC.tree.noself _ (by simpa using this.symm)
  have hupd : ∀ r, Function.update (Function.update σ.cdt destSl (σ.cdt srcSl)) srcSl none r =
      if r = srcSl then none else if r = destSl then σ.cdt srcSl else σ.cdt r := by
    intro r
    by_cases h1 : r = srcSl
    · subst r; simp
    · by_cases h2 : r = destSl
      · subst r; simp [h1]
      · simp [h1, h2]
  have hpar_fix : ∀ q, G.par (cslotAddrA srcSl) = some q →
      (Equiv.swap (cslotAddrA srcSl) (cslotAddrA destSl)) q = q := by
    intro q hq
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; subst h; exact hC.tree.noself _ hq
    · intro h; subst h; exact hnpd _ hq
  have hcp : ∀ x, Fl4Proofs.P3.Mdb.conjPar (Equiv.swap (cslotAddrA srcSl) (cslotAddrA destSl)) G.par x =
      (G.par ((Equiv.swap (cslotAddrA srcSl) (cslotAddrA destSl)) x)).map
        (Equiv.swap (cslotAddrA srcSl) (cslotAddrA destSl)) := by
    intro x; simp [Fl4Proofs.P3.Mdb.conjPar, Equiv.symm_swap]
  have hfix : ∀ sl, AbsSlotA th sl → sl ≠ srcSl → sl ≠ destSl →
      (Equiv.swap (cslotAddrA srcSl) (cslotAddrA destSl)) (cslotAddrA sl) = cslotAddrA sl := by
    intro sl hsl h1 h2
    exact Equiv.swap_apply_of_ne_of_ne (fun h => h1 (cslotAddrA_inj hP hsl hs h))
      (fun h => h2 (cslotAddrA_inj hP hsl hd h))
  refine CdtRelA.mkA htr ?_ ?_ ?_ ?_ ?_
  · intro sl hsl
    show Option.map cslotAddrA (σ'.cdt sl) = Fl4Proofs.P3.Mdb.conjPar _ G.par (cslotAddrA sl)
    rw [hcdt, hcp]; simp only [hupd]
    by_cases h1 : sl = srcSl
    · rw [h1]
      simp only [↓reduceIte, reduceCtorEq, Option.map_none, Equiv.swap_apply_left, hpd]
    · by_cases h2 : sl = destSl
      · rw [h2]
        simp only [hne.symm, ↓reduceIte, hss, Equiv.swap_apply_right]
        rw [hC.cdt srcSl hs]
        cases hq : G.par (cslotAddrA srcSl) with
        | none => rfl
        | some q => simp [hpar_fix q hq]
      · simp only [h1, h2, ↓reduceIte, hfix sl hsl h1 h2]
        rw [← hC.cdt sl hsl]
        by_cases h3 : σ.cdt sl = some srcSl
        · simp [h3]
        · rw [if_neg h3]
          cases hq : σ.cdt sl with
          | none => rfl
          | some q =>
            have hq' := (hC.cdt_slot sl q hq).2
            have hqs : q ≠ srcSl := fun h => h3 (by rw [hq, h])
            have hqd : q ≠ destSl := fun h => hnc sl (by rw [hq, h])
            simp [hfix q hq' hqs hqd]
  · intro sl q hq
    rw [hcdt] at hq; simp only [hupd] at hq
    by_cases h1 : sl = srcSl
    · rw [h1] at hq; simp at hq
    · by_cases h2 : sl = destSl
      · rw [h2] at hq
        simp only [hne.symm, ↓reduceIte, hss] at hq
        exact ⟨h2 ▸ hd, (hC.cdt_slot _ _ hq).2⟩
      · simp only [h1, h2, ↓reduceIte] at hq
        by_cases h3 : σ.cdt sl = some srcSl
        · rw [if_pos h3] at hq; cases hq; exact ⟨(hC.cdt_slot _ _ h3).1, hd⟩
        · rw [if_neg h3] at hq; exact hC.cdt_slot _ _ hq
  · intro sl hsl
    rw [hio, hrev _ hsl]
    by_cases h1 : sl = srcSl
    · rw [h1]; simp [hne]
    · by_cases h2 : sl = destSl
      · rw [h2]; simp [hne.symm, hC.orig srcSl hs]
      · simp only [Function.update_of_ne h1, Function.update_of_ne h2, h1, h2, ↓reduceIte]
        exact hC.orig sl hsl
  · intro a b hab
    change Fl4Proofs.P3.Mdb.conjPar _ G.par a = some b at hab
    rw [hcp] at hab
    simp only [Option.map_eq_some_iff] at hab
    obtain ⟨b0, hb0, -⟩ := hab
    obtain ⟨sl0, hsl0, he0⟩ := hC.par_slot _ _ hb0
    by_cases h1 : (Equiv.swap (cslotAddrA srcSl) (cslotAddrA destSl)) a = (cslotAddrA srcSl)
    · have : a = cslotAddrA destSl := by
        have := congrArg (Equiv.swap (cslotAddrA srcSl) (cslotAddrA destSl)) h1; simpa using this
      exact ⟨destSl, hd, this.symm⟩
    · by_cases h2 : (Equiv.swap (cslotAddrA srcSl) (cslotAddrA destSl)) a = (cslotAddrA destSl)
      · rw [h2, hpd] at hb0; cases hb0
      · have ha1 : a ≠ (cslotAddrA srcSl) := fun h => h2 (by rw [h]; simp)
        have ha2 : a ≠ (cslotAddrA destSl) := fun h => h1 (by rw [h]; simp)
        exact ⟨sl0, hsl0, he0.trans (Equiv.swap_apply_of_ne_of_ne ha1 ha2)⟩
  · -- (gen 7) every parent is original: `src`'s children now name `dest`, which takes `src`'s flag
    intro sl q hq
    rw [hcdt] at hq; simp only [hupd] at hq
    rw [hio]
    by_cases h1 : sl = srcSl
    · rw [h1] at hq; simp at hq
    · by_cases h2 : sl = destSl
      · rw [h2] at hq
        simp only [hne.symm, ↓reduceIte, hss] at hq
        have hqs : q ≠ srcSl := fun h => hss (by rw [hq, h])
        have hqd : q ≠ destSl := fun h => hnc srcSl (by rw [hq, h])
        rw [Function.update_of_ne hqs, Function.update_of_ne hqd]; exact hC.po _ _ hq
      · simp only [h1, h2, ↓reduceIte] at hq
        by_cases h3 : σ.cdt sl = some srcSl
        · rw [if_pos h3] at hq; cases hq
          rw [Function.update_of_ne hne.symm, Function.update_self]; exact hC.po _ _ h3
        · rw [if_neg h3] at hq
          have hqs : q ≠ srcSl := fun h => h3 (by rw [hq, h])
          have hqd : q ≠ destSl := fun h => hnc sl (by rw [hq, h])
          rw [Function.update_of_ne hqs, Function.update_of_ne hqd]; exact hC.po _ _ hq

end cdt

/-! ## The joint leaf -/

/-- The ghost after moving `src` to `dst` (x86 `renG` with the transposition; A64 P1's `cdt.move_cap.tree`). -/
def mvGA (G : MdbGhostA) (src dst : U64) : MdbGhostA :=
  ⟨renG dst src G.chains, Fl4Proofs.P3.Mdb.conjPar (Equiv.swap dst src) G.par⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxHeartbeats 2000000 in
/-- **FL4's `cdt::move_cap` refines l4v `cap_move`** between two CNode slots (module docstring; x86
`move_refines`). -/
theorem cap_move_refinesA {T Ω Sg OS : Set U64} {th : TypedHeapA} {kb : U64} (s : S) (σ : State Unit)
    (G : MdbGhostA) (hR : StateRelA th (L.mem s) σ) (hC : CdtRelA st th s σ G) (hP : PlaceA th kb)
    (hO : OSOK T Ω Sg OS) (hT : TreeA st OS G.chains G.par s) (hsub : ∀ y, IsSlotA th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA th y → capA st s y = .Null)
    {ps : U64} {rs : Nat} (hps : th ps = some (.cnode rs)) {ids : List Bool} (hls : ids.length = rs)
    {pd : U64} {rd : Nat} (hpd : th pd = some (.cnode rd)) {idd : List Bool} (hld : idd.length = rd)
    (hsn : capAtA (L.mem s) (cslotAddrA (ps.bv, ids)) ≠ .Null)
    (hdn : capAtA (L.mem s) (cslotAddrA (pd.bv, idd)) = .Null)
    (hdc : obj.sext48 (cslotAddrA (pd.bv, idd)) = ok (cslotAddrA (pd.bv, idd)))
    {nc : capability.Cap} {ac : Cap} (hca : CapRelA nc ac) (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hal : UA nc (capA st s (cslotAddrA (ps.bv, ids)))) :
    cdt.move_cap st s nc (cslotAddrA (ps.bv, ids)) (cslotAddrA (pd.bv, idd)) ⦃ s' =>
      ∃ σ', ((), σ') ∈ (capMove (Z := Unit) ac (ps.bv, ids) (pd.bv, idd) σ).1 ∧ StateRelA th (L.mem s') σ' ∧
        CdtRelA st th s' σ' (mvGA G (cslotAddrA (ps.bv, ids)) (cslotAddrA (pd.bv, idd))) ∧
        TreeA st OS (mvGA G (cslotAddrA (ps.bv, ids)) (cslotAddrA (pd.bv, idd))).chains
          (mvGA G (cslotAddrA (ps.bv, ids)) (cslotAddrA (pd.bv, idd))).par s' ∧ SpecSlotA σ σ' ∧
        ∀ y, IsSlotA th y → capAtA (L.mem s') y = .Null ∨ capAtA (L.mem s') y = capAtA (L.mem s) y ∨
          capAtA (L.mem s') y = nc ⦄ := by
  have hAs : AbsSlotA th (ps.bv, ids) := ⟨ps, rfl, Or.inl (by rw [hls]; exact hps)⟩
  have hAd : AbsSlotA th (pd.bv, idd) := ⟨pd, rfl, Or.inl (by rw [hld]; exact hpd)⟩
  have hsS := hAs.isSlot hP
  have hdS := hAd.isSlot hP
  have hsG : cslotAddrA (ps.bv, ids) ∈ G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hsS, hsn⟩
  have hdG : cslotAddrA (pd.bv, idd) ∉ G.chains.flatten := fun m => ((hT.lk.members _).1 m).2 hdn
  have hsd : cslotAddrA (ps.bv, ids) ≠ cslotAddrA (pd.bv, idd) := fun e => hdG (e ▸ hsG)
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  obtain ⟨css, hks, hwfs, -⟩ := hR.cnode ps rs hps
  obtain ⟨csd, hkd, hwfd, -⟩ := hR.cnode pd rd hpd
  refine WP.spec_mono (WP.spec_and (WP.spec_and (cdt.move_cap.tree hO hT hsG (hsub _ hdS) hdn hdc hw hn hal)
    (cdt.move_cap.lr hO (LR.self s) (hsub _ hsS) (hsub _ hdS) hsd hdc hw (fun h => inOS _ (F.pvm _ hsG h))
      (fun h => inOS _ (F.nxm _ hsG h))))
    (moveCap_bitA hO (hsub _ hsS) (hsub _ hdS) hsd hw (fun h => inOS _ (F.pvm _ hsG h))
      (fun h => inOS _ (F.nxm _ hsG h)))) ?_
  rintro s' ⟨⟨hT', -, ed, es, ek⟩, hb, hdb, hsb⟩
  -- the caps after
  have hk' : ∀ y, IsSlotA th y → y ≠ cslotAddrA (ps.bv, ids) → y ≠ cslotAddrA (pd.bv, idd) →
      capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy e1 e2 => ek y (hsub y hy) e1 e2
  -- the spec: `set_cap` at `dest`, then at `src`
  have h1 : ((), setCnA σ pd.bv rd csd idd ac) ∈ (setCap (Z := Unit) ac (pd.bv, idd) σ).1 :=
    setCap_cnode_memA ac hkd hwfd hld
  obtain ⟨css1, hk1, hwf1⟩ : ∃ c, (setCnA σ pd.bv rd csd idd ac).kheap ps.bv = some (.cnode rs c) ∧
      wellFormedCnodeN rs c := by
    by_cases e : ps = pd
    · subst e
      rw [hps] at hpd
      obtain rfl : rs = rd := by injection hpd with h; injection h
      rw [hks] at hkd
      obtain rfl : css = csd := by injection hkd with h; injection h
      exact ⟨_, by simp [setCnA], wf_updA ac hwfs hld⟩
    · exact ⟨css, by simp only [setCnA]; rw [Function.update_of_ne (bv_ne e)]; exact hks, hwfs⟩
  have h2 : ((), setCnA (setCnA σ pd.bv rd csd idd ac) ps.bv rs css1 ids .nullCap) ∈
      (setCap (Z := Unit) .nullCap (ps.bv, ids) (setCnA σ pd.bv rd csd idd ac)).1 :=
    setCap_cnode_memA .nullCap hk1 hwf1 hls
  -- the CSpace relation, through the mixed memory
  have hR1 : StateRelA th (mixA (L.mem s) (L.mem s') (cslotAddrA (ps.bv, ids))) (setCnA σ pd.bv rd csd idd ac) := by
    refine StateRelA.setCn hR hP hpd hkd hld ?_ (fun y hy hyd => ?_) rfl
    · rw [capAt_mixA_other _ _ (slot_ne8 hP hsS hdS hsd.symm)]
      show CapRelA (capA st s' _) ac
      rw [ed]; exact hca
    · by_cases e : y = cslotAddrA (ps.bv, ids)
      · rw [e]; exact capAt_mixA_self _ _ _
      · rw [capAt_mixA_other _ _ (slot_ne8 hP hsS hy e)]; exact hk' y hy e hyd
  have hR2 : StateRelA th (L.mem s') (setCnA (setCnA σ pd.bv rd csd idd ac) ps.bv rs css1 ids .nullCap) := by
    refine StateRelA.setCn hR1 hP hps hk1 hls ?_ (fun y hy hys => ?_) rfl
    · show CapRelA (capA st s' _) _
      rw [es]; exact CapRelA.null
    · exact (capAt_mixA_other _ _ (slot_ne8 hP hsS hy hys)).symm
  refine ⟨_, capMove_memA h1 h2, hR2.of_kheap rfl, CdtRelA.moveA hP hC hAs hAd hsG hdG ?_ rfl rfl ?_, hT',
    ((SpecSlotA.ofSetCnA idd ac hkd).trans (SpecSlotA.ofSetCnA ids .nullCap hk1)).trans (SpecSlotA.fin _ _ _),
    fun y hy => ?_⟩
  · refine hT'.sub (fun y hy => hsub y hy) fun y hy hn' => ?_
    have e1 : y ≠ cslotAddrA (ps.bv, ids) := fun e => hn' (e ▸ hsS)
    have e2 : y ≠ cslotAddrA (pd.bv, idd) := fun e => hn' (e ▸ hdS)
    rw [ek y hy e1 e2]; exact hnul y hy hn'
  · intro sl hsl
    by_cases e1 : sl = (pd.bv, idd)
    · rw [if_pos e1, e1]; exact revA_of_bit hdb
    · rw [if_neg e1]
      by_cases e2 : sl = (ps.bv, ids)
      · rw [if_pos e2, e2]; exact revA_of_zero hsb
      · rw [if_neg e2]
        exact revA_of_keep (hb _ (hsub _ (hsl.isSlot hP)) (fun h => e2 (cslotAddrA_inj hP hsl hAs h))
          (fun h => e1 (cslotAddrA_inj hP hsl hAd h)))
  · by_cases e1 : y = cslotAddrA (ps.bv, ids)
    · exact Or.inl (by rw [e1]; exact es)
    · by_cases e2 : y = cslotAddrA (pd.bv, idd)
      · exact Or.inr (Or.inr (by rw [e2]; exact ed))
      · exact Or.inr (Or.inl (hk' y hy e1 e2))

variable {A : Type}

/-- **FL4's `cdt::move_cap` refines l4v `cap_move` with the whole relation** (module docstring; ruling 11:09Z
step 2). `hno`: the new cap names counted objects (it is derived from the source cap at the call site). -/
theorem cap_move_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {ps : U64} {rs : Nat} (hps : Z.th ps = some (.cnode rs)) {ids : List Bool} (hls : ids.length = rs)
    {pd : U64} {rd : Nat} (hpd : Z.th pd = some (.cnode rd)) {idd : List Bool} (hld : idd.length = rd)
    (hsn : capAtA (L.mem s) (cslotAddrA (ps.bv, ids)) ≠ .Null)
    (hdn : capAtA (L.mem s) (cslotAddrA (pd.bv, idd)) = .Null)
    (hdc : obj.sext48 (cslotAddrA (pd.bv, idd)) = ok (cslotAddrA (pd.bv, idd)))
    {nc : capability.Cap} {ac : Cap} (hca : CapRelA nc ac) (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hal : UA nc (capA st s (cslotAddrA (ps.bv, ids)))) (hno : CapObjOkA Z nc) :
    cdt.move_cap st s nc (cslotAddrA (ps.bv, ids)) (cslotAddrA (pd.bv, idd)) ⦃ s' =>
      ∃ σ', ((), σ') ∈ (capMove (Z := Unit) ac (ps.bv, ids) (pd.bv, idd) σ).1 ∧
        JAtZAX (L := L) AR { Z with G := mvGA Z.G (cslotAddrA (ps.bv, ids)) (cslotAddrA (pd.bv, idd)) } s' a σ' m ∧
        TreeA st OS (mvGA Z.G (cslotAddrA (ps.bv, ids)) (cslotAddrA (pd.bv, idd))).chains
          (mvGA Z.G (cslotAddrA (ps.bv, ids)) (cslotAddrA (pd.bv, idd))).par s' ⦄ := by
  have hO := E.sys.ent.os
  have hsS : IsSlotA Z.th (cslotAddrA (ps.bv, ids)) :=
    AbsSlotA.isSlot E.j.1.place ⟨ps, rfl, Or.inl (by rw [hls]; exact hps)⟩
  have hsG : cslotAddrA (ps.bv, ids) ∈ Z.G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hsS, hsn⟩
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  have hdS : IsSlotA Z.th (cslotAddrA (pd.bv, idd)) :=
    AbsSlotA.isSlot E.j.1.place ⟨pd, rfl, Or.inl (by rw [hld]; exact hpd)⟩
  refine WP.spec_mono (WP.spec_and (cap_move_refinesA s σ Z.G E.j.1.st E.j.1.cdt E.j.1.place hO hT hsub hnul
    hps hls hpd hld hsn hdn hdc hca hw hn hal) (moveCap_osA hO (hsub _ hsS) (hsub _ hdS)
      (fun h => inOS _ (F.pvm _ hsG h)) (fun h => inOS _ (F.nxm _ hsG h)))) ?_
  rintro s' ⟨⟨σ', hm, hst, hcdt, hT', hSS, hcs⟩, hw'⟩
  refine ⟨σ', hm, E.j.of_slotWrites hw' (fun b hb' hb => footN_offA E b hb hb')
    (FootNA.aligned E.j.1 (bxi_nodes E.sys.ent.bxi) E.scAl E.ap.vcAl) _ hSS hst hcdt fun y hy => ?_, hT'⟩
  rcases hcs y hy with e | e | e <;> rw [e]
  · exact CapObjOkA.null Z
  · exact E.j.capObj hy
  · exact hno

end

end

end Fl4ProofsA64.P3
