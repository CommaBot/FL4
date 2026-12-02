/-
P1 (aarch64, A64-S1A gen 41): a fresh HighVSpace root has a valid table
descriptor at entry 511. The preceding loop copies only entries below 511.
-/
import Fl4ProofsA64.P1.MdbVUC

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}

/-- Setting the valid and table bits establishes the reserved descriptor's tag. -/
private theorem highDescTag (v : U64) : ((v ||| 1#u64 ||| 2#u64) &&& 3#u64) = 3#u64 := by
  rw [UScalar.eq_equiv_bv_eq]
  simp only [UScalar.bv_and, UScalar.bv_or]
  rw [BitVec.or_assoc]
  change (v.bv ||| 3#64) &&& 3#64 = 3#64
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.getLsbD_and, BitVec.getLsbD_or]
  exact fun _ h => Or.inr h

set_option maxHeartbeats 2000000 in
/-- The final write of the initializer sets both descriptor tag bits in entry 511. -/
theorem vspace.init_high_vspace.hiTag (hA : P0.ArchTotal ar) (s : S) (a : A) {b : U64}
    (hal : b.val % 8 = 0) (hf : b.val + 4096 ≤ 2 ^ 64) :
    vspace.init_high_vspace st ar s a b ⦃ r => L.mem r.1 (wa b 4088#u64) &&& 3#u64 = 3#u64 ⦄ := by
  unfold vspace.init_high_vspace
  simp only [lift, bind_ok]
  refine WP.spec_bind (vspace.init_high_vspace_loop.win hA s a hal hf) fun s1 _ => ?_
  have h511 : vspace.HIGH_L0_INDEX.val = 511 := by simp [vspace.HIGH_L0_INDEX]
  obtain ⟨idx, hi, hv⟩ := spec_exA (U64.mul_spec (x := vspace.HIGH_L0_INDEX) (y := 8#u64)
    (by rw [h511]; scalar_tac))
  have hidx : idx = 4088#u64 := UScalar.eq_of_val_eq (by simp only [hv, h511]; decide)
  rw [hi, hidx, bind_ok]
  try simp only [lift, bind_ok]
  refine WP.spec_bind (P0.layout.paddr.p0 _) fun addr _ => ?_
  rw [eq_of_spec_fd P0.Consts.vspace.D_PXN_TABLE.spec, bind_ok,
    eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec]
  simp only [lift, bind_ok]
  refine WP.spec_bind (LawfulStore.write_spec s1 _ _) fun s2 e => ?_
  subst e
  have ha : Aligned (wa b 4088#u64) := by
    unfold Aligned
    have h88 : (4088#u64 : U64).val = 4088 := rfl
    rw [wadd_val (by rw [h88]; omega), h88]
    omega
  exact (WP.spec_ok _).2 (by rw [L.mem_wr_same ha]; exact highDescTag _)

set_option maxHeartbeats 2000000 in
/-- The type-14 object creation has the initialized reserved entry. -/
theorem create_object.highInit (hA : P0.ArchTotal ar) (s : S) (a : A) (nt b us : U64)
    (hn : nt.val = 14) (hal : b.val % 8 = 0) (hf : b.val + 4096 ≤ 2 ^ 64) :
    objects.create_object st ar s a nt b us false ⦃ r => L.mem r.2.1 (wa b 4088#u64) &&& 3#u64 = 3#u64 ⦄ := by
  obtain rfl : nt = 14#u64 := UScalar.eq_of_val_eq (by simp [hn])
  unfold objects.create_object objects.create_arch_object
  simp (config := { decide := true }) only [fl4_abi.consts.object.Tcb, fl4_abi.consts.object.Endpoint,
    fl4_abi.consts.object.Notification, fl4_abi.consts.object.CapTable, fl4_abi.consts.object.Untyped,
    fl4_abi.consts.object.SchedContext, fl4_abi.consts.object.Reply, fl4_abi.consts.object.ArmPageTable,
    fl4_abi.consts.object.ArmVSpace, fl4_abi.consts.object.ArmVcpu, fl4_abi.consts.object.ArmStage2VSpace,
    fl4_abi.consts.object.ArmHighVSpace, ↓reduceIte, ite_true, ite_false]
  refine WP.spec_bind (vspace.init_high_vspace.hiTag hA s a hal hf) ?_
  rintro ⟨s1, a1⟩ h
  exact (WP.spec_ok _).2 h

/-- The initialized root descriptors of the first `j` objects in a type-14 window. -/
def WinHi (st : machine.Store S) [L : LawfulStore st] (s : S) (base nt us : U64) (j : Nat) : Prop :=
  nt.val = 14 → ∀ i < j, L.mem s (wa (bjA base (zA nt.val us) i) 4088#u64) &&& 3#u64 = 3#u64

/-- The reserved word is aligned and lies inside the corresponding 8 KiB object. -/
theorem WinHi.addr {base nt us : U64} {j count : Nat} (hn : nt.val = 14) (hj : j < count)
    (ha : base.val % 8 = 0) (hf : base.val + count * 2 ^ (zA nt.val us).val ≤ 2 ^ 64) :
    (bjA base (zA nt.val us) j).val = base.val + j * 8192 ∧
      (bjA base (zA nt.val us) j).val + 8192 ≤ 2 ^ 64 ∧
      (bjA base (zA nt.val us) j).val % 8 = 0 ∧
      (wa (bjA base (zA nt.val us) j) 4088#u64).val = base.val + j * 8192 + 4088 ∧
      Aligned (wa (bjA base (zA nt.val us) j) 4088#u64) := by
  have hz : (zA nt.val us).val = 13 := by rw [hn]; exact zA_14 us
  obtain ⟨hv, h8, hout⟩ := bj_win (z := zA nt.val us) hj hf ha (by omega)
  have pow : (2 : Nat) ^ (zA nt.val us).val = 8192 := by rw [hz]; decide
  rw [pow] at hv hout hf
  have h88 : (4088#u64 : U64).val = 4088 := rfl
  have hfit : (bjA base (zA nt.val us) j).val + 8192 ≤ 2 ^ 64 := by rw [hv]; omega
  have haddr : (wa (bjA base (zA nt.val us) j) 4088#u64).val = base.val + j * 8192 + 4088 := by
    rw [wadd_val (by rw [h88]; omega), hv, h88]
  refine ⟨hv, hfit, h8, haddr, ?_⟩
  unfold Aligned
  rw [haddr]
  omega

end Fl4ProofsA64.P1.W7.R.ST
