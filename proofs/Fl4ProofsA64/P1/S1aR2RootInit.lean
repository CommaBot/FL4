/-
P1 (aarch64): initialize the root-slot contract at Retype.
Named premises: none. KTab is the existing architecture premise.
-/
import Fl4ProofsA64.P1.MdbArmVsV
import Fl4ProofsA64.P1.S1aR2Contract
import Fl4ProofsA64.P1.S1aKTab
import Fl4ProofsA64.P1.S1aHiInit

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add
local notation "ws" => core.num.U64.wrapping_sub

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}
  {Kt : Set U64} {KLv : U64 → Nat}

private theorem rootWordVal {p o : U64} {limit : Nat} (fit : p.val + limit ≤ 2 ^ 64)
    (bound : o.val < limit) : (wa p o).val = p.val + o.val :=
  wadd_val (by omega)

private theorem rootWordAligned {p o : U64} (base : p.val % 8 = 0) (off : o.val % 8 = 0) :
    Aligned (wa p o) := by
  unfold Aligned
  rw [wa_val]
  omega

private theorem highCopiesWrite {p i word : U64} {s : S} (al : p.val % 8 = 0)
    (fit : p.val + 4096 ≤ 2 ^ 64) (bound : i.val < 4096) (iAl : i.val % 8 = 0)
    (h : S1aHighCopies st Kt s p)
    (copy : i.val < 4088 → word &&& 3#u64 = 3#u64 →
      wa (word &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Kt) :
    S1aHighCopies st Kt (L.wr s (wa p i) word) p := by
  intro o ob oa edge
  have hi := rootWordVal fit bound
  have ho := rootWordVal fit (by omega : o.val < 4096)
  have wi := rootWordAligned al iAl
  by_cases eq : o = i
  · subst o
    rw [L.mem_wr_same wi] at edge ⊢
    exact copy ob edge
  · have ne : (wa p i).val ≠ (wa p o).val := by
      rw [hi, ho]
      intro same
      exact eq (UScalar.eq_of_val_eq (by omega))
    rw [L.mem_wr_ne wi (rootWordAligned al oa) ne] at edge ⊢
    exact h o ob oa edge

set_option maxHeartbeats 2000000 in
private theorem vspace.initHighCopiesLoop (hA : P0.ArchTotal ar) (K : KTab ar Kt KLv)
    (s : S) (a : A) {p : U64} (al : p.val % 8 = 0) (fit : p.val + 4096 ≤ 2 ^ 64)
    (initial : S1aHighCopies st Kt s p) :
    vspace.init_high_vspace_loop st ar s a p 0#u64 ⦃ out => S1aHighCopies st Kt out p ⦄ := by
  have last : vspace.HIGH_L0_INDEX.val = 511 := by simp [vspace.HIGH_L0_INDEX]
  unfold vspace.init_high_vspace_loop
  refine loop.spec_decr_nat (measure := fun x => 511 - x.2.val)
    (inv := fun x => x.2.val ≤ 511 ∧ S1aHighCopies st Kt x.1 p) _ _ _ ?_ ⟨by simp, initial⟩
  rintro ⟨q, i⟩ ⟨bound, copies⟩
  simp only at bound copies ⊢
  unfold vspace.init_high_vspace_loop.body
  by_cases test : i < vspace.HIGH_L0_INDEX
  · rw [if_pos test]
    have before : i.val < 511 := by have ht : i.val < vspace.HIGH_L0_INDEX.val := test; omega
    refine WP.spec_bind (spec_eqv (hA.kernel_ttbr1_entry a 0#u64 i)) fun word ⟨read, _⟩ => ?_
    refine WP.spec_bind (Pₘ := fun q' => S1aHighCopies st Kt q' p) ?_ fun q' result => ?_
    · split
      · obtain ⟨off, eq, val⟩ := spec_exA (U64.mul_spec (x := i) (y := 8#u64) (by scalar_tac))
        rw [eq, bind_ok]
        simp only [lift, bind_ok]
        refine WP.spec_mono (LawfulStore.write_spec q _ _) fun q'' wr => ?_
        subst q''
        have vo : off.val = i.val * 8 := by simpa using val
        exact highCopiesWrite al fit (by omega) (by omega) copies
          (fun _ tag => (K.l0 a i word before read tag).1)
      · exact (WP.spec_ok _).2 copies
    · obtain ⟨next, eq, val⟩ := spec_exA (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
      rw [eq, bind_ok, WP.spec_ok]
      have vn : next.val = i.val + 1 := by simpa using val
      have nextBound : next.val ≤ 511 := by omega
      have decrease : 511 - next.val < 511 - i.val := by omega
      first | exact ⟨⟨nextBound, result⟩, decrease⟩ | exact ⟨nextBound, result, decrease⟩
  · rw [if_neg test, WP.spec_ok]
    exact copies

set_option maxHeartbeats 2000000 in
/-- The HighVSpace initializer obtains all copied edges from the existing kernel table premise. -/
theorem vspace.init_high_vspace.copies (hA : P0.ArchTotal ar) (K : KTab ar Kt KLv)
    (s : S) (a : A) {p : U64} (al : p.val % 8 = 0) (fit : p.val + 4096 ≤ 2 ^ 64)
    (zero : S1aRootZero st s p (· < 4088)) :
    vspace.init_high_vspace st ar s a p ⦃ out => S1aHighCopies st Kt out.1 p ⦄ := by
  have initial : S1aHighCopies st Kt s p := by
    intro o ho h8 edge
    rw [zero o ho h8] at edge
    cases edge
  unfold vspace.init_high_vspace
  simp only [lift, bind_ok]
  refine WP.spec_bind (vspace.initHighCopiesLoop hA K s a al fit initial) fun q copies => ?_
  have last : vspace.HIGH_L0_INDEX.val = 511 := by simp [vspace.HIGH_L0_INDEX]
  obtain ⟨idx, eq, val⟩ := spec_exA (U64.mul_spec (x := vspace.HIGH_L0_INDEX) (y := 8#u64)
    (by rw [last]; scalar_tac))
  have index : idx = 4088#u64 := UScalar.eq_of_val_eq (by simp only [val, last]; decide)
  rw [eq, index, bind_ok]
  try simp only [lift, bind_ok]
  refine WP.spec_bind (P0.layout.paddr.p0 _) fun _ _ => ?_
  rw [eq_of_spec_fd P0.Consts.vspace.D_PXN_TABLE.spec, bind_ok,
    eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, bind_ok, eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec]
  simp only [lift, bind_ok]
  refine WP.spec_bind (LawfulStore.write_spec q _ _) fun _ wr => ?_
  subst wr
  exact (WP.spec_ok _).2 (highCopiesWrite (i := 4088#u64) al fit (by decide) (by decide) copies
    (fun outside _ => (by decide : ¬ (4088#u64 : U64).val < 4088) outside |>.elim))

private theorem highPrivateWord {p o : U64} (fit : p.val + 8192 ≤ 2 ^ 64) (bound : o.val < 4096) :
    (wa (wa p 4096#u64) o).val = p.val + 4096 + o.val := by
  have off : (4096#u64 : U64).val = 4096 := rfl
  have part := rootWordVal fit (by decide : (4096#u64 : U64).val < 8192)
  rw [rootWordVal (limit := 4096) (by rw [part, off]; omega) bound, part, off]

private theorem highPrivateAddress {p : U64} (canon : CapRt.Canonical p)
    (al : p.val % 8192 = 0) (fits : p.val + 8192 ≤ 2 ^ 64) :
    CapRt.Canonical (wa p 4096#u64) ∧ (wa p 4096#u64).val % 4096 = 0 := by
  have value : (wa p 4096#u64).val = p.val + 4096 :=
    rootWordVal (limit := 8192) fits (by decide)
  exact ⟨canon_reg (sb := 13) canon al (by decide) (by omega) (by omega), by omega⟩

private theorem highPrivateDescriptor {p : U64} (canon : CapRt.Canonical p) (al : p.val % 4096 = 0) :
    wa ((((ws p layout.PPTR_BASE &&& vspace.ADDR_MASK) ||| 576460752303423488#u64 ||| 1#u64 ||| 2#u64)
      &&& vspace.ADDR_MASK)) layout.PPTR_BASE = p := by
  have address := paddr_andM canon al
  rw [address]
  have masked : ((ws p layout.PPTR_BASE ||| 576460752303423488#u64 ||| 1#u64 ||| 2#u64) &&& vspace.ADDR_MASK) =
      ws p layout.PPTR_BASE := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and, UScalar.val_or, vspace.ADDR_MASK.val_eq]
    let physical := (ws p layout.PPTR_BASE).val
    change ((physical ||| 576460752303423488 ||| 1 ||| 2) &&& 281474976706560) = physical
    rw [nat_or_offM (physical ||| 576460752303423488 ||| 1) (c := 2) (by decide),
      nat_or_offM (physical ||| 576460752303423488) (c := 1) (by decide),
      nat_or_offM physical (c := 576460752303423488) (by decide)]
    simpa only [UScalar.val_and, vspace.ADDR_MASK.val_eq] using congrArg UScalar.val address
  rw [masked, UScalar.eq_equiv_bv_eq]
  simp [core.num.U64.wrapping_add_bv_eq, core.num.U64.wrapping_sub_bv_eq]

/-- The initializer links entry 511 to the root's own private second granule. -/
theorem vspace.init_high_vspace.privateLink (hA : P0.ArchTotal ar) (s : S) (a : A) {p : U64}
    (canon : CapRt.Canonical p) (al : p.val % 8192 = 0) (fit : p.val + 8192 ≤ 2 ^ 64) :
    vspace.init_high_vspace st ar s a p ⦃ out =>
      wa (L.mem out.1 (wa p 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE = wa p 4096#u64 ⦄ := by
  have pAligned : p.val % 8 = 0 := by omega
  have ⟨l1Canon, l1Aligned⟩ := highPrivateAddress canon al fit
  unfold vspace.init_high_vspace
  simp only [lift, bind_ok]
  refine WP.spec_bind (vspace.init_high_vspace_loop.win hA s a pAligned (by omega)) fun q _ => ?_
  have last : vspace.HIGH_L0_INDEX.val = 511 := by simp [vspace.HIGH_L0_INDEX]
  obtain ⟨idx, eq, val⟩ := spec_exA (U64.mul_spec (x := vspace.HIGH_L0_INDEX) (y := 8#u64)
    (by rw [last]; scalar_tac))
  have index : idx = 4088#u64 := UScalar.eq_of_val_eq (by simp only [val, last]; decide)
  rw [eq, index, bind_ok]
  try simp only [lift, bind_ok]
  refine WP.spec_bind (paddr_spec _) fun physical value => ?_
  subst value
  rw [eq_of_spec_fd P0.Consts.vspace.D_PXN_TABLE.spec, bind_ok,
    eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, bind_ok, eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec]
  simp only [lift, bind_ok]
  refine WP.spec_bind (LawfulStore.write_spec q _ _) fun _ wr => ?_
  subst wr
  exact (WP.spec_ok _).2 (by
    rw [L.mem_wr_same (rootWordAligned pAligned (by decide))]
    exact highPrivateDescriptor l1Canon l1Aligned)

/-- The initializer frames the entire private granule, including the user slots. -/
theorem vspace.init_high_vspace.privateEmpty (hA : P0.ArchTotal ar) (s : S) (a : A) {p : U64}
    (al : p.val % 8 = 0) (fit : p.val + 8192 ≤ 2 ^ 64)
    (empty : S1aRootZero st s (wa p 4096#u64) (· < 4096)) :
    vspace.init_high_vspace st ar s a p ⦃ out =>
      S1aRootZero st out.1 (wa p 4096#u64) (· < 4096) ⦄ := by
  refine WP.spec_mono (vspace.init_high_vspace.win hA s a al (by omega)) fun _ writes o bound oa => ?_
  have address := highPrivateWord fit bound
  exact (writes.mem_eq (by unfold Aligned; rw [address]; omega) (by simp only [InWin, address]; omega)).trans
    (empty o bound oa)

/-- A newly initialized HighVSpace root: copied kernel edges, the private link and an empty private granule. -/
def S1aHighInit (st : machine.Store S) [L : LawfulStore st] (Kt : Set U64) (s : S) (p : U64) : Prop :=
  S1aHighCopies st Kt s p ∧
    wa (L.mem s (wa p 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE = wa p 4096#u64 ∧
    S1aRootZero st s (wa p 4096#u64) (· < 4096)

/-- The HighVSpace initializer establishes all three clauses on a zeroed, aligned root. -/
theorem vspace.init_high_vspace.rootSlots (hA : P0.ArchTotal ar) (K : KTab ar Kt KLv)
    (s : S) (a : A) {p : U64} (canon : CapRt.Canonical p) (al : p.val % 8192 = 0) (fit : p.val + 8192 ≤ 2 ^ 64)
    (header : S1aRootZero st s p (· < 4088))
    (privateZero : S1aRootZero st s (wa p 4096#u64) (· < 4096)) :
    vspace.init_high_vspace st ar s a p ⦃ out => S1aHighInit st Kt out.1 p ⦄ :=
  WP.spec_and (vspace.init_high_vspace.copies hA K s a (by omega) (by omega) header)
    (WP.spec_and (vspace.init_high_vspace.privateLink hA s a canon al fit)
      (vspace.init_high_vspace.privateEmpty hA s a (by omega) fit privateZero))

set_option maxHeartbeats 2000000 in
/-- The type-14 initializer establishes `S1aHighInit`. -/
theorem create_object.highRootSlots (hA : P0.ArchTotal ar) (K : KTab ar Kt KLv)
    (s : S) (a : A) (nt p us : U64) (high : nt.val = 14) (canon : CapRt.Canonical p)
    (al : p.val % 8192 = 0) (fit : p.val + 8192 ≤ 2 ^ 64)
    (header : S1aRootZero st s p (· < 4088))
    (privateZero : S1aRootZero st s (wa p 4096#u64) (· < 4096)) :
    objects.create_object st ar s a nt p us false ⦃ out => S1aHighInit st Kt out.2.1 p ⦄ := by
  obtain rfl : nt = 14#u64 := UScalar.eq_of_val_eq (by simp [high])
  unfold objects.create_object objects.create_arch_object
  simp (config := { decide := true }) only [fl4_abi.consts.object.Tcb, fl4_abi.consts.object.Endpoint,
    fl4_abi.consts.object.Notification, fl4_abi.consts.object.CapTable, fl4_abi.consts.object.Untyped,
    fl4_abi.consts.object.SchedContext, fl4_abi.consts.object.Reply, fl4_abi.consts.object.ArmPageTable,
    fl4_abi.consts.object.ArmVSpace, fl4_abi.consts.object.ArmVcpu, fl4_abi.consts.object.ArmStage2VSpace,
    fl4_abi.consts.object.ArmHighVSpace, ↓reduceIte, ite_true, ite_false]
  refine WP.spec_bind (vspace.init_high_vspace.rootSlots hA K s a canon al fit header privateZero) ?_
  rintro ⟨q, a'⟩ h
  exact (WP.spec_ok _).2 h

private theorem highSlotsCongr {s q : S} {p : U64}
    (keep : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa p o) = L.mem s (wa p o))
    (keepPrivate : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem q (wa (wa p 4096#u64) o) = L.mem s (wa (wa p 4096#u64) o))
    (h : S1aHighInit st Kt s p) : S1aHighInit st Kt q p := by
  refine ⟨fun o bound al edge => ?_, ?_, fun o bound al => (keepPrivate o bound al).trans (h.2.2 o bound al)⟩
  · rw [keep o (by omega) al] at edge ⊢
    exact h.1 o bound al edge
  · rw [keep 4088#u64 (by decide) (by decide)]
    exact h.2.1

/-- The initialized HighVSpace objects of the first `j` batch positions. -/
def S1aHighBatch (st : machine.Store S) [L : LawfulStore st] (Kt : Set U64)
    (s : S) (base size : U64) (j : Nat) : Prop :=
  ∀ i < j, S1aHighInit st Kt s (bjA base size i)

private theorem highBatchAddr {base size : U64} {count n : Nat} (hsize : size.val = 13)
    (bound : n < count) (al : base.val % 8 = 0)
    (fit : base.val + count * 2 ^ size.val ≤ 2 ^ 64) :
    (bjA base size n).val = base.val + n * 8192 ∧
      (bjA base size n).val % 8 = 0 ∧ (bjA base size n).val + 8192 ≤ 2 ^ 64 := by
  obtain ⟨hv, ha, hwin⟩ := bj_win (z := size) bound fit al (by omega)
  rw [hsize] at hv hwin fit
  exact ⟨hv, ha, by omega⟩

private theorem create_object.highBatch (hA : P0.ArchTotal ar) (K : KTab ar Kt KLv)
    {H1 : Heap} {s0 s : S} {a : A} {base nt us : U64} {j count : Nat}
    (high : nt.val = 14) (hi : j < count) (al : base.val % 8 = 0)
    (full : base.val % 8192 = 0) (canon : CapRt.Canonical (bjA base (zA nt.val us) j))
    (fit : base.val + count * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (zero : ZTc st H1 s0 base (zA nt.val us) count s j)
    (done : S1aHighBatch st Kt s base (zA nt.val us) j) :
    objects.create_object st ar s a nt (bjA base (zA nt.val us) j) us false ⦃ out =>
      S1aHighBatch st Kt out.2.1 base (zA nt.val us) (j + 1) ⦄ := by
  have size : (zA nt.val us).val = 13 := by rw [high, zA_14]
  obtain ⟨hv, ha, hf⟩ := highBatchAddr size hi al fit
  have upper : (j + 1) * 8192 ≤ count * 8192 := Nat.mul_le_mul_right _ (by omega)
  have empty : ∀ b : U64, Aligned b → base.val + j * 8192 ≤ b.val →
      b.val < base.val + count * 8192 → L.mem s b = 0#u64 := by
    simpa only [size, show (2 : Nat) ^ 13 = 8192 by decide] using zero.2.1
  have aligned : (bjA base (zA nt.val us) j).val % 8192 = 0 := by rw [hv]; omega
  refine WP.spec_mono (WP.spec_and (create_object.highRootSlots hA K s a nt _ us high canon aligned hf ?_ ?_)
    (create_object.highW hA s a nt _ us false high ha (by omega))) ?_
  · intro o lim oa
    have v := rootWordVal hf (by omega : o.val < 8192)
    exact empty _ (rootWordAligned ha oa) (by rw [v, hv]; omega) (by rw [v, hv]; omega)
  · intro o offBound oa
    have v := highPrivateWord hf offBound
    exact empty _ (by unfold Aligned; rw [v]; omega) (by rw [v, hv]; omega) (by rw [v, hv]; omega)
  · rintro out ⟨current, _, framed⟩ i hi'
    by_cases eq : i = j
    · subst i
      exact current
    · have lt : i < j := by omega
      obtain ⟨v, ai, fi⟩ := highBatchAddr size (lt_trans lt hi) al fit
      refine highSlotsCongr ?_ ?_ (done i lt)
      · intro o lim oa
        have b := rootWordVal fi (by omega : o.val < 8192)
        exact framed.mem_eq (rootWordAligned ai oa) (by simp only [InWin, b, hv, v]; omega)
      · intro o offBound oa
        have b := highPrivateWord fi offBound
        exact framed.mem_eq (by unfold Aligned; rw [b]; omega) (by simp only [InWin, b, hv, v]; omega)

private theorem highSlotsInWin {s q : S} {p : U64} (al : p.val % 8 = 0)
    (fit : p.val + 8192 ≤ 2 ^ 64)
    (keep : ∀ b : U64, Aligned b → InWin p 8192 b → L.mem q b = L.mem s b)
    (old : S1aHighInit st Kt s p) : S1aHighInit st Kt q p := by
  refine highSlotsCongr ?_ ?_ old
  · intro o bound oa
    have v := rootWordVal fit (by omega : o.val < 8192)
    exact keep _ (rootWordAligned al oa) (by unfold InWin; rw [v]; omega)
  · intro o offBound oa
    have v := highPrivateWord fit offBound
    exact keep _ (by unfold Aligned; rw [v]; omega) (by unfold InWin; rw [v]; omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- The RAM Retype loop produces the HighVSpace slot facts at every new batch position. -/
theorem untyped.retype.highRootSlots (hA : P0.ArchTotal ar) (K : KTab ar Kt KLv)
    {H1 : Heap} {Cs Sg OS : Set U64} {s : S} {slot p sb fi base nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS s slot p sb fi false base nt us dest off win) (high : nt.val = 14)
    (full : base.val % 2 ^ (zA nt.val us).val = 0) (a : A) :
    untyped.retype st ar s a slot false base nt us dest off win false ⦃ out =>
      S1aHighBatch st Kt out.2.1 base (zA nt.val us) win.val ⦄ := by
  obtain ⟨_, al, hfi, lower, upper, injective, canonical, _⟩ := C.ar
  obtain ⟨⟨live, _, ut, UZ, _⟩, _, hks⟩ := C.stz
  obtain ⟨G, par, mdb, _, _, null, _, tree, unique⟩ := live
  have T : TreeA st OS G par s := ⟨mdb, tree, unique⟩
  have headAl := nodeAt_aligned C.n0 (by rw [debug_val] <;> omega) (by rw [debug_val] <;> omega)
  have headOff := KsOffA.node hks C.core0 C.n0 (by rw [debug_val]; omega)
  obtain ⟨_, _, fi'⟩ := ut_rangeA (capA_ut_b C.cap) (by
    have h := T.ut.reg slot C.src (by rw [C.cap]; exact physA_ut _ _ _ _)
    rwa [C.cap] at h)
  have fit := upper.trans fi'
  have size : (zA nt.val us).val = 13 := by rw [high, zA_14]
  have wide : base.val % 8192 = 0 := by simpa only [size, show (2 : Nat) ^ 13 = 8192 by decide] using full
  refine WP.spec_mono (untyped.retype.lvRG hA C.heap C.os T null ut UZ a C.src C.cap nt us dest off win base
    false rfl C.hn C.hz al hfi lower upper headAl C.nc headOff C.hd C.dO C.dn C.dc injective canonical C.hus
    (Z2 := fun q j => j ≤ win.val ∧ S1aHighBatch st Kt q base (zA nt.val us) j) ?_ ?_ ?_) fun _ h => h.2.2.2.2
  · intro q a' j hj zero _ inv
    exact WP.spec_mono (create_object.highBatch hA K high hj al wide (canonical _ hj) fit zero inv.2) fun _ fresh =>
      ⟨by omega, fresh⟩
  · rintro q q' j ⟨count, batch⟩ writes
    refine ⟨count, ?_⟩
    intro i hi
    have lt := lt_of_lt_of_le hi count
    obtain ⟨pos, ia, fi⟩ := highBatchAddr size lt al fit
    have inBatch : (i + 1) * 8192 ≤ win.val * 8192 := Nat.mul_le_mul_right _ (by omega)
    rw [size] at upper
    norm_num at upper
    refine highSlotsInWin ia fi ?_ (batch i hi)
    intro b aligned inside
    change (bjA base (zA nt.val us) i).val ≤ b.val ∧
      b.val < (bjA base (zA nt.val us) i).val + 8192 at inside
    rw [pos] at inside
    exact writes.mem_eq aligned (in_free_not_capw C.heap ut C.src C.cap (by omega) (by omega))
  · exact fun _ _ => ⟨Nat.zero_le _, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

section zeroBatch
variable {H1 : Heap} {Sg OS : Set U64} {s q : S}
  {slot p sb base nt us dest off win : U64} {i : Nat}

private theorem CrtE.zeroRootWord (E : CrtE st H1 Sg OS s q slot p sb false base nt us dest off win)
    (nw : ¬ WKA nt) (al : base.val % 8 = 0)
    (fit : base.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (hi : i < win.val) (sizes : 3 ≤ (zA nt.val us).val) {o : U64}
    (bound : o.val < 2 ^ (zA nt.val us).val) (oa : o.val % 8 = 0) :
    L.mem q (wa (bjA base (zA nt.val us) i) o) = 0#u64 := by
  obtain ⟨pos, ia, winEnd⟩ := bj_win (z := zA nt.val us) hi fit al sizes
  have objectFits : (bjA base (zA nt.val us) i).val + 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := winEnd.trans fit
  have word := rootWordVal objectFits bound
  exact E.zero rfl nw _ (rootWordAligned ia oa) (by rw [word, pos]; omega) (by rw [word]; omega)

/-- A new ordinary table or root that writes no descriptors stays zero throughout its allocation. -/
theorem CrtE.zeroTable (E : CrtE st H1 Sg OS s q slot p sb false base nt us dest off win)
    (kind : nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 13) (al : base.val % 8 = 0)
    (fit : base.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64) (hi : i < win.val) :
    S1aRootZero st q (bjA base (zA nt.val us) i) (· < 2 ^ (zA nt.val us).val) := by
  have noWrites : ¬ WKA nt := by rcases kind with h | h | h <;> simp [WKA, h]
  have size : 3 ≤ (zA nt.val us).val := by rcases kind with h | h | h <;> simp [zA, h]
  exact fun _ bound aligned => E.zeroRootWord noWrites al fit hi size bound aligned

/-- Retype's native root words are zero, including the upper half. -/
theorem CrtE.nativeRootSlots (E : CrtE st H1 Sg OS s q slot p sb false base nt us dest off win)
    (nt8 : nt.val = 8) (al : base.val % 8 = 0)
    (fit : base.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64) (hi : i < win.val) :
    S1aRootZero st q (bjA base (zA nt.val us) i) (fun o => 2048 ≤ o ∧ o < 4096) := by
  have size : (zA nt.val us).val = 12 := by rw [nt8]; simp [zA]
  exact fun _ bound oa => E.zeroRootWord (by simp [WKA, nt8]) al fit hi (by omega) (by simpa [size] using bound.2) oa

/-- Retype's Stage-2 root words are zero throughout the full allocation. -/
theorem CrtE.stage2RootSlots (E : CrtE st H1 Sg OS s q slot p sb false base nt us dest off win)
    (nt13 : nt.val = 13) (al : base.val % 8 = 0)
    (fit : base.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64) (hi : i < win.val) (n : U64) :
    S1aRootZero st q (bjA base (zA nt.val us) i)
      (fun o => s1aTableWidth 1#u64 n (s1aTopShift 1#u64 n) ≤ o ∧ o < 8192) := by
  have size : (zA nt.val us).val = 13 := by rw [nt13]; simp [zA]
  exact fun _ bound oa => E.zeroRootWord (by simp [WKA, nt13]) al fit hi (by omega) (by simpa [size] using bound.2) oa

end zeroBatch

end Fl4ProofsA64.P1.W7.R.ST
