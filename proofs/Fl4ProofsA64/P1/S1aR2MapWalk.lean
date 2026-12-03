/-
P1 (aarch64): exact descriptor slots and shared table descent.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Domains

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

private theorem unpackF_mask (word : BitVec 64) :
    CapRt.unpackF word &&& CapRt.M48 = word &&& CapRt.M48 := by
  unfold CapRt.unpackF
  split <;> apply BitVec.eq_of_getElem_eq <;> intro i hi
  all_goals simp only [BitVec.getElem_and, BitVec.getElem_or]
  all_goals interval_cases i <;> simp [CapRt.M48]

/-- Cap decoding preserves exactly the IPA bits consumed in the Stage-2 walk. -/
theorem s1aCapAddress_unpack (n va : U64) :
    s1aCapAddress 1#u64 n (⟨CapRt.unpackF va.bv⟩ : U64) = va.val % 2 ^ s1aIpaWidth n := by
  have low : (CapRt.unpackF va.bv).toNat % 2 ^ 48 = va.val % 2 ^ 48 := by
    have bits := congrArg BitVec.toNat (unpackF_mask va.bv)
    change (CapRt.unpackF va.bv).toNat % 2 ^ 48 = va.bv.toNat % 2 ^ 48
    simpa only [BitVec.toNat_and, show CapRt.M48.toNat = 2 ^ 48 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] using bits
  have dvd : (2 : Nat) ^ s1aIpaWidth n ∣ 2 ^ 48 := by
    unfold s1aIpaWidth
    split
    · decide
    · split <;> decide
  unfold s1aCapAddress
  rw [ite_eq_left rfl]
  change (CapRt.unpackF va.bv).toNat % 2 ^ s1aIpaWidth n = va.val % 2 ^ s1aIpaWidth n
  rw [← Nat.mod_mod_of_dvd _ dvd, low, Nat.mod_mod_of_dvd _ dvd]

/-- The cap written by Stage-2 PageTable Map preserves the ASID and the
walk address after normalization, including when the saved address has bit 47 set. -/
theorem s1aPageTableEncodeS2 (p asid va n : U64) (ptr : CapRt.Canonical p)
    (id : asid.val < 2 ^ 20) (bound : va.val < 2 ^ s1aIpaWidth n) :
    let c := capability.Cap.PageTable p true asid va
    ∃ saved, CapRt.decodeF (CapRt.encodeF c).1 (CapRt.encodeF c).2 = .PageTable p true asid saved ∧
      s1aCapAddress 1#u64 n saved = va.val := by
  let saved : U64 := ⟨CapRt.unpackF va.bv⟩
  have encode : CapRt.encodeF (.PageTable p true asid va) = CapRt.encodeF (.PageTable p true asid saved) := by
    simp only [CapRt.encodeF]
    have low : saved.bv &&& 0xffffffffffff#64 = va.bv &&& 0xffffffffffff#64 := unpackF_mask va.bv
    rw [low]
  refine ⟨saved, ?_, (s1aCapAddress_unpack n va).trans (Nat.mod_eq_of_lt bound)⟩
  rw [encode]
  exact CapRt.rt_PageTable p true asid saved ⟨ptr, id, CapRt.unpackF_canonical va.bv⟩

/-- Size alignment makes the descriptor's recorded target equal to its
output base at the selected page or block level. -/
theorem s1aLeafTarget.ofDescTo {word p : U64} {shift : Nat} (desc : DescTo word p)
    (bound : shift ≤ 47) (aligned : p.val % 2 ^ shift = 0) :
    s1aLeafTarget word shift = p := by
  let address := word &&& vspace.ADDR_MASK
  have maskEq : ept.ADDR_MASK = vspace.ADDR_MASK :=
    UScalar.eq_of_val_eq (by simp only [P0.Consts.ept.ADDR_MASK.val_eq, P0.Consts.vspace.ADDR_MASK.val_eq])
  have recorded : core.num.U64.wrapping_add address layout.PPTR_BASE = p :=
    desc.elim id (fun h => by rwa [maskEq] at h)
  have power : (2 : Nat) ^ shift ∣ 2 ^ 47 := Nat.pow_dvd_pow 2 bound
  have baseAligned : (2 : Nat) ^ shift ∣ layout.PPTR_BASE.val := by
    rw [P0.Consts.layout.PPTR_BASE.val_eq]
    exact power.trans (by decide)
  have wraps : (2 : Nat) ^ shift ∣ UScalar.size UScalarTy.U64 := by
    have size : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [UScalar.size_def, UScalarTy.numBits]
    rw [size]
    exact Nat.pow_dvd_pow 2 (by omega)
  have addrAligned : address.val % 2 ^ shift = 0 := by
    have eq := congrArg UScalar.val recorded
    rw [core.num.U64.wrapping_add_val_eq] at eq
    rw [← eq, Nat.mod_mod_of_dvd _ wraps, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd baseAligned, Nat.add_zero, Nat.mod_mod] at aligned
    exact aligned
  let mask : U64 := ⟨BitVec.ofNat 64 (2 ^ shift - 1)⟩
  have maskVal : mask.val = 2 ^ shift - 1 := by
    change (2 ^ shift - 1) % (2 ^ 64) = 2 ^ shift - 1
    apply Nat.mod_eq_of_lt
    have small := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : shift < 64)
    omega
  have zero : address &&& mask = 0#u64 := UScalar.eq_of_val_eq (by
    rw [UScalar.val_and, maskVal, Nat.and_two_pow_sub_one_eq_mod]
    exact addrAligned)
  unfold s1aLeafTarget
  change core.num.U64.wrapping_add (address &&& ~~~mask) layout.PPTR_BASE = p
  rw [and_not_of address mask zero]
  exact recorded

section frame

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {OS : Set U64} {s : S}

/-- Recover size alignment from the device-frame invariant or the typed heap. -/
theorem s1aFrameAligned (heap : HeapOK H) (ram : FrameOK st H OS s) (device : DevFrAl st OS s)
    {x p rights asid va bits : U64} {sz : capability.FrameSize} {dev mapped ept : Bool}
    (hx : x ∈ OS) (cap : capA st s x = .Frame p sz rights dev mapped ept asid va)
    (size : sz.bits = ok bits) : p.val % 2 ^ bits.val = 0 := by
  cases dev
  · exact heap.align p (.other bits.val) (ram x hx p sz rights mapped ept asid va cap bits size)
  · exact device x hx p sz rights mapped ept asid va cap bits size

end frame

section entry

/-- The walk reads a stride-eight descriptor at the exact masked index. -/
theorem ept.entry_addr.exactOffset (t va sh mask : U64) (hsh : sh.val < 64) (hmask : mask.val ≤ 1023) :
    ept.entry_addr t va sh mask ⦃ addr => ∃ off : U64,
      off.val = ((va.val >>> sh.val) &&& mask.val) * 8 ∧
      addr = core.num.U64.wrapping_add t off ⦄ := by
  unfold ept.entry_addr
  simp only [lift, bind_ok]
  have reduced : (sh &&& 63#u64).val = sh.val := by
    rw [UScalar.val_and, show (63#u64 : U64).val = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hsh]
  have h63 : (sh &&& 63#u64).val < 64 := by rwa [reduced]
  step as ⟨idx, shifted⟩
  have bound : (idx &&& mask).val ≤ 1023 := by
    rw [UScalar.val_and]
    exact Nat.le_trans Nat.and_le_right hmask
  let off := core.num.U64.wrapping_mul (idx &&& mask) 8#u64
  have offset : off.val = ((va.val >>> sh.val) &&& mask.val) * 8 := by
    have wrap : off.val = (idx &&& mask).val * 8 := by
      dsimp [off]
      rw [UScalar.val_and] at bound
      simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
      omega
    rw [wrap, UScalar.val_and, shifted, reduced]
  exact ⟨off, offset, rfl⟩

/-- Native and HighVSpace use the same address arithmetic with a nine-bit index. -/
theorem vspace.entry_addr.exactOffset (t va sh : U64) (hsh : sh.val < 64) :
    vspace.entry_addr t va sh ⦃ addr => ∃ off : U64,
      off.val = ((va.val >>> sh.val) &&& 511) * 8 ∧
      addr = core.num.U64.wrapping_add t off ⦄ := by
  change ept.entry_addr t va sh 511#u64 ⦃ addr => ∃ off : U64,
    off.val = ((va.val >>> sh.val) &&& 511) * 8 ∧ addr = core.num.U64.wrapping_add t off ⦄
  exact ept.entry_addr.exactOffset t va sh 511#u64 hsh (by decide)

end entry

/-- The walked slot covers the normalized address at its page-table level. -/
structure S1aSlotAt {S : Type _} (st : machine.Store S) [L : LawfulStore st]
    (Pp : Set U64) (n : U64) (s : S) (tag asid : U64) (address shift : Nat) (slot : U64) : Prop where
  entry : ∃ t : U64, ∃ base : Nat, ∃ off : U64,
    S1aPath st Pp n s tag asid shift base t ∧ off.val < s1aTableWidth tag n shift ∧
      off.val % 8 = 0 ∧ slot = core.num.U64.wrapping_add t off ∧
      base % 2 ^ (shift + 9) = 0 ∧
      let first := base + off.val / 8 * 2 ^ shift
      first ≤ address ∧ address < first + 2 ^ shift ∧ s1aUserRange tag n first (2 ^ shift)

theorem s1aChildIndex (address base shift : Nat)
    (level : shift = 12 ∨ shift = 21 ∨ shift = 30)
    (aligned : base % 2 ^ (shift + 9) = 0) (lo : base ≤ address)
    (hi : address < base + 2 ^ (shift + 9)) :
    (address >>> shift) &&& 511 = (address - base) / 2 ^ shift := by
  rw [Nat.shiftRight_eq_div_pow, show 511 = 2 ^ 9 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rcases level with rfl | rfl | rfl <;> norm_num at * <;> omega

theorem s1aIpaChildIndex (n : U64) (va shift : Nat)
    (level : shift = 12 ∨ shift = 21 ∨ shift = 30) :
    (va >>> shift) &&& 511 = ((va % 2 ^ s1aIpaWidth n) >>> shift) &&& 511 := by
  simp only [Nat.shiftRight_eq_div_pow, show 511 = 2 ^ 9 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  unfold s1aIpaWidth
  split
  · rcases level with rfl | rfl | rfl <;> norm_num <;> omega
  · split <;> rcases level with rfl | rfl | rfl <;> norm_num <;> omega

/-- A valid frame size has one of the shifts supported by the concrete map. -/
theorem s1aFrameShift {size : capability.FrameSize} {bits : U64} (h : size.bits = ok bits) :
    bits.val = 12 ∨ bits.val = 21 ∨ bits.val = 30 := by
  cases size <;> simp only [capability.FrameSize.bits] at h <;> rw [← okinj h] <;> decide

private theorem S1aPath.shift_le {S : Type _} {st : machine.Store S} [L : LawfulStore st]
    {Pp : Set U64} {n tag a t : U64} {s : S} {shift base : Nat}
    (path : S1aPath st Pp n s tag a shift base t) : shift ≤ s1aTopShift tag n := by
  exact path.geometry.2.elim (fun h => h.1.le) (fun h => h.1.le)

/-- Descending through a table descriptor selects the corresponding subrange. -/
theorem S1aSlotAt.child {S : Type _} {st : machine.Store S} [L : LawfulStore st]
    {Pp : Set U64} {n tag a slot off next : U64} {s : S} {address shift : Nat}
    (parent : S1aSlotAt st Pp n s tag a address shift slot)
    (level : shift = 21 ∨ shift = 30 ∨ shift = 39)
    (valid : (L.mem s slot &&& 3#u64) = 3#u64)
    (index : off.val = ((address >>> (shift - 9)) &&& 511) * 8)
    (nextAddr : next = core.num.U64.wrapping_add
      (core.num.U64.wrapping_add (L.mem s slot &&& vspace.ADDR_MASK) layout.PPTR_BASE) off) :
    S1aSlotAt st Pp n s tag a address (shift - 9) next := by
  obtain ⟨t, base, word, path, width, stride, slotEq, baseAlign, start, finish, region⟩ := parent.entry
  let first := base + word.val / 8 * 2 ^ shift
  change first ≤ address at start
  change address < first + 2 ^ shift at finish
  have depth : 12 < shift := by omega
  have nextDepth : shift - 9 < s1aTopShift tag n := by have := path.shift_le; omega
  have nextLevel : shift - 9 = 12 ∨ shift - 9 = 21 ∨ shift - 9 = 30 := by omega
  have endEq : shift - 9 + 9 = shift := by omega
  have childAlign : first % 2 ^ (shift - 9 + 9) = 0 := by
    rw [endEq]
    have divides : (2 : Nat) ^ shift ∣ 2 ^ (shift + 9) := Nat.pow_dvd_pow 2 (by omega)
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_add (divides.trans (Nat.dvd_of_mod_eq_zero baseAlign)) ((dvd_refl _).mul_left _))
  have idx := s1aChildIndex address first (shift - 9) nextLevel childAlign start (by rwa [endEq])
  rw [idx] at index
  have desc : (L.mem s (core.num.U64.wrapping_add t word) &&& 3#u64) = 3#u64 := slotEq ▸ valid
  have path' := S1aPath.child path depth width stride region desc
  let unit : Nat := 2 ^ (shift - 9)
  have positive : 0 < unit := by dsimp [unit]; positivity
  have scale : 512 * unit = 2 ^ shift := by
    dsimp only [unit]
    rw [show (512 : Nat) = 2 ^ 9 from rfl, ← Nat.pow_add, show 9 + (shift - 9) = shift by omega]
  change off.val = (address - first) / unit * 8 at index
  have offDiv : off.val / 8 = (address - first) / unit := by omega
  have indexBound : (address - first) / unit < 512 := (Nat.div_lt_iff_lt_mul positive).2 (by rw [scale]; omega)
  have parts := Nat.div_add_mod (address - first) unit
  have remainder := Nat.mod_lt (address - first) positive
  have blockEnd : (off.val / 8 + 1) * unit ≤ 512 * unit :=
    Nat.mul_le_mul_right unit (by omega)
  rw [Nat.add_mul, Nat.one_mul, scale] at blockEnd
  refine ⟨_, first, off, path', ?_, by omega, ?_, childAlign, ?_, ?_, ?_⟩
  · rw [s1aTableWidth, ite_eq_right nextDepth.ne]
    omega
  · rwa [slotEq] at nextAddr
  · change first + off.val / 8 * unit ≤ address
    rw [offDiv, Nat.mul_comm]
    omega
  · change address < first + off.val / 8 * unit + unit
    rw [offDiv, Nat.mul_comm]
    omega
  · apply path'.slotRange
    · rw [s1aTableWidth, ite_eq_right nextDepth.ne]
      omega
    · exact fun _ h => (nextDepth.ne h).elim

section walk
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {Pp : Set U64} {n tag asid : U64} {s : S} {address : Nat}

abbrev ExactSlot (x : U64 × U64 × U64) : Prop :=
  x.2.2.val ≤ 3 ∧ x.1.val = 12 + 9 * x.2.2.val ∧
    S1aSlotAt st Pp n s tag asid address x.1.val x.2.1

private theorem ept.is_table.edge (e sh : U64) :
    ept.is_table e sh ⦃ b => b = true ↔ 12 < sh.val ∧ (e &&& 3#u64) = 3#u64 ⦄ := by
  unfold ept.is_table
  split
  · rename_i above
    rw [eq_of_spec_fd P0.Consts.ept.D_VALID.spec, eq_of_spec_fd P0.Consts.ept.D_TABLE_OR_PAGE.spec]
    have combined : (1#u64 ||| 2#u64) = 3#u64 := by decide
    simp only [lift, bind_ok, combined]
    have h : 12 < sh.val := by simpa [P0.Consts.ept.PAGE_BITS.val_eq] using above
    exact (WP.spec_ok _).2 (by simp [h])
  · rename_i notAbove
    have h : ¬ 12 < sh.val := by simpa [P0.Consts.ept.PAGE_BITS.val_eq] using notAbove
    exact (WP.spec_ok _).2 (by simp [h])

set_option maxHeartbeats 2000000 in
/-- Both hardware translation stages use the same descent after the initial slot. -/
theorem ept.lookup_slot_loop.exactStop (va shift slot rem : U64)
    (index : ∀ k, k = 12 ∨ k = 21 ∨ k = 30 → (va.val >>> k) &&& 511 = (address >>> k) &&& 511)
    (init : ExactSlot (st := st) (Pp := Pp) (n := n) (s := s) (tag := tag) (asid := asid)
      (address := address) (shift, slot, rem)) :
    ept.lookup_slot_loop st s va shift slot rem ⦃ result =>
      S1aSlotAt st Pp n s tag asid address result.1.val result.2 ∧
        (12 < result.1.val → (L.mem s result.2 &&& 3#u64) ≠ 3#u64) ⦄ := by
  unfold ept.lookup_slot_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.val)
    (inv := ExactSlot (st := st) (Pp := Pp) (n := n) (s := s) (tag := tag) (asid := asid) (address := address))
  · rintro ⟨sh, sl, rm⟩ ⟨rmBound, shEq, current⟩
    simp only at rmBound shEq current
    dsimp only
    unfold ept.lookup_slot_loop.body
    split
    · rename_i live
      have positive : 0 < rm.val := by simpa using live
      rw [L.read_eq, bind_ok]
      refine WP.spec_bind (ept.is_table.edge _ sh) fun table result => ?_
      split
      · rename_i yes
        have parentLevel : sh.val = 21 ∨ sh.val = 30 ∨ sh.val = 39 := by omega
        have childLevel : sh.val - 9 = 12 ∨ sh.val - 9 = 21 ∨ sh.val - 9 = 30 := by omega
        let deeper := core.num.U64.wrapping_sub sh 9#u64
        have deeperVal : deeper.val = sh.val - 9 := by
          dsimp only [deeper]
          simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]
          omega
        have deeperBound : deeper.val < 64 := by omega
        have sameMask : ept.ADDR_MASK = vspace.ADDR_MASK :=
          UScalar.eq_of_val_eq (by simp only [P0.Consts.ept.ADDR_MASK.val_eq, P0.Consts.vspace.ADDR_MASK.val_eq])
        step as ⟨rm', rmEq⟩
        simp only [lift, bind_ok, ept.table_of, layout.pptr, sameMask]
        refine WP.spec_bind (ept.entry_addr.exactOffset _ va deeper 511#u64 deeperBound (by decide)) ?_
        rintro next ⟨off, offEq, nextEq⟩
        have pos : off.val = ((address >>> (sh.val - 9)) &&& 511) * 8 := by
          rw [offEq, deeperVal, show (511#u64 : U64).val = 511 from rfl, index _ childLevel]
        have found := current.child parentLevel (result.mp yes).2 pos nextEq
        have exactNext : ExactSlot (st := st) (Pp := Pp) (n := n) (s := s) (tag := tag) (asid := asid)
            (address := address) (deeper, next, rm') := by
          refine ⟨by simp only; omega, ?_, ?_⟩
          · simp only; rw [deeperVal]; omega
          · simp only; rw [deeperVal]; exact found
        refine (WP.spec_ok _).2 ?_
        exact ⟨exactNext.1, exactNext.2.1, exactNext.2.2, by change rm'.val < rm.val; omega⟩
      · rename_i no
        exact (WP.spec_ok _).2 ⟨current, fun above entry => no (result.mpr ⟨above, entry⟩)⟩
    · rename_i done
      have remZero : ¬ 0 < rm.val := by simpa using done
      exact (WP.spec_ok _).2 ⟨current, fun above => by
        change 12 < sh.val at above
        omega⟩
  · exact init

/-- Both hardware translation stages use the same descent after the initial slot. -/
theorem ept.lookup_slot_loop.exactPath (va shift slot rem : U64)
    (index : ∀ k, k = 12 ∨ k = 21 ∨ k = 30 → (va.val >>> k) &&& 511 = (address >>> k) &&& 511)
    (init : ExactSlot (st := st) (Pp := Pp) (n := n) (s := s) (tag := tag) (asid := asid)
      (address := address) (shift, slot, rem)) :
    ept.lookup_slot_loop st s va shift slot rem ⦃ result =>
      S1aSlotAt st Pp n s tag asid address result.1.val result.2 ⦄ :=
  WP.spec_mono (ept.lookup_slot_loop.exactStop va shift slot rem index init) fun _ h => h.1

omit L in
theorem vspace.lookup_pt_slot_loop.unfoldOnce (va sh slot rem : U64) :
    vspace.lookup_pt_slot_loop st s va sh slot rem =
      (do
        let step ← vspace.lookup_pt_slot_loop.body st s va sh slot rem
        match step with
        | .cont (nextShift, nextSlot, nextRem) =>
          vspace.lookup_pt_slot_loop st s va nextShift nextSlot nextRem
        | .done result => ok result) := by
  conv_lhs => unfold vspace.lookup_pt_slot_loop; rw [loop]
  congr 1
  funext step
  cases step with
  | cont args => obtain ⟨_, _, _⟩ := args; rfl
  | done result => rfl

omit L in
private theorem lookupLoopEq (va shift slot rem : U64) :
    vspace.lookup_pt_slot_loop st s va shift slot rem = ept.lookup_slot_loop st s va shift slot rem := by
  unfold vspace.lookup_pt_slot_loop ept.lookup_slot_loop vspace.lookup_pt_slot_loop.body ept.lookup_slot_loop.body
    vspace.is_table ept.is_table vspace.entry_addr ept.entry_addr vspace.table_of ept.table_of
    vspace.PAGE_BITS ept.PAGE_BITS vspace.D_VALID ept.D_VALID vspace.D_TABLE_OR_PAGE ept.D_TABLE_OR_PAGE
    vspace.ADDR_MASK ept.ADDR_MASK
  rfl

/-- At a termination above L3, the descriptor is not a table edge. -/
theorem vspace.lookup_pt_slot_loop.exactStop (va shift slot rem : U64)
    (init : ExactSlot (st := st) (Pp := Pp) (n := n) (s := s) (tag := tag) (asid := asid)
      (address := va.val) (shift, slot, rem)) :
    vspace.lookup_pt_slot_loop st s va shift slot rem ⦃ result =>
      S1aSlotAt st Pp n s tag asid va.val result.1.val result.2 ∧
        (12 < result.1.val → (L.mem s result.2 &&& 3#u64) ≠ 3#u64) ⦄ := by
  rw [lookupLoopEq]
  exact ept.lookup_slot_loop.exactStop va shift slot rem (fun _ _ => rfl) init

/-- The native and HighVSpace walks reuse the same exact slot invariant. -/
theorem vspace.lookup_pt_slot_loop.exactPath (va shift slot rem : U64)
    (init : ExactSlot (st := st) (Pp := Pp) (n := n) (s := s) (tag := tag) (asid := asid)
      (address := va.val) (shift, slot, rem)) :
    vspace.lookup_pt_slot_loop st s va shift slot rem ⦃ result =>
      S1aSlotAt st Pp n s tag asid va.val result.1.val result.2 ⦄ := by
  rw [lookupLoopEq]
  exact ept.lookup_slot_loop.exactPath va shift slot rem (fun _ _ => rfl) init
end walk

end Fl4ProofsA64.P1.W7.R.ST
