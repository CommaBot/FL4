/-
P3 (aarch64, A64-P3 S3 gen 20, ruling 19:57Z item 1): **Stage-1 `ARMPageMap`** — FL4's `vspace::decode_frame`
(`vspace.rs` 687–729) at label `ARMPageMap`, i.e. `decode_page_map` (731–785), on a plain (`is_ept = false`)
`Cap::Frame` with a Stage-1 root (`Cap::Pml4`) in the first extra slot, against l4v's `decode_frame_invocation`
(`decode_fr_inv_map`, `ArchDecode_A`) followed by `set_thread_state Restart` and `perform_page_invocation`
(`perform_pg_inv_map`, `Arch_A`). The A64 twin of x86's `P3/VsFrameMap` / `P3/VsFrameMapRel`, on gen 19's
`P3/VsMapA` pieces (`check_vspace`, `top_iffA`, `lookup_pt_slotA`, `write_storePteA`).

* **Rights** (`capability.rs`, `vspace.rs` 135–181): `rights_readableA` (FL4's `rights_readable` is l4v's
  `AllowRead ∈ R`), `mask_vmA` (`mask_vm_rights` of `Rights::from_word` is l4v's `mask_vm_rights R (data_to_rights
  w)`), `ap_bits_eqA` / `pteRights_apA` (the AP bits read back by `rights_of` are the masked rights).
* **The descriptor** (`make_user_page`, `vspace.rs` 184–197): `mup_specA` (its value is the address bits of
  `paddr` or-ed with a constant `mupCA` of the device / AP / page / execute-never choices), `mupC_factsA` (the
  constant's bits, by evaluation), `mup_fieldsA`, `attrs_mupA`, **`pteRel_mupA`** (the descriptor is
  `PteRelA`-related at depth `k` to l4v's `make_user_pte (addrFromPPtr p) (attribs_from_word attr) vm R sz`).
* **`install_page`** (`vspace.rs` 854–869): `install_pageA` — its memory effect is the single descriptor write (a
  break-before-make writes 0 first), its arch effect a chain of `invalidate_page` / `cache_op` (`FlA`).
* **The spec side**: `rootCmpA` (l4v's `find_vspace_for_asid` and root compare, shared with `decode_pt_inv_map`:
  `ptTailA` is `rootCmpA … ptRestA`), `check_vspaceGA` (gen 19's `check_vspaceA` for any continuation), `frRestA`
  / `frRest_runA` (`decode_fr_inv_map` after the root compare), `frDec_truncA`, `frDec_noRootA`, `frDec_bodyA`,
  `frInv_mapA`, `perfPgMap_memA` (an outcome of `perform_pg_inv_map`, machine-only after the store).
* **`restart_setcapA`**: the caller's restart and the in-place cap write of the invoked slot, both sides
  (`JEntA.restartA`, A64 P1's `set_cap_eq`, `StateRelA.setAbsA`), with `VsRelA` after them (as in gen 19's
  `pt_map_refinesA`, factored for the page map and the `JAtZAX` lifts).
* **`page_map_refinesA`** (x86 `frame_map_rel`): FL4's decode either fails with an error `VsErrRelA`-related to the
  spec decode's and nothing changed, or succeeds: the spec decodes the map deterministically, and after
  `set_thread_state cur Restart`, `perform_page_invocation` has an outcome `VsRelA`-related to FL4's written memory
  at the same ghosts (`PgMapRelA`). FL4's result is the arch flush chain `FlA` ending in `Ok` (the TLB / cache
  maintenance is not related: `machine.Arch` is trusted, x86's `ArchRefines`).

**Decode-site hypotheses** (not named premises; listed for the premise accounting as gen 19's `UnmPtA`):
* **`FrPlA`** [J-side, decode-site] — the invoked frame's physical address is aligned to its size and below 2^44
  (PORTING.md's **[P]** bound), and FL4's mapped test `asid != 0` agrees with the cap's `mapped` flag (`mapped ↔ asid
  ≠ 0`: `unmapped_frame` clears both, ASID 0 is never assigned, `VsRelA.asid0`). Discharged later from A64 P1's
  frame-cap invariants (object alignment, `UtInvA`) and S1A's ASID facts.
* `hS1` / `hHi` (the extra cap is no `Ept` / `HighVSpace` cap: Stage-1 roots only, ruling), the restart's case
  hypotheses, `hsub`, `hab`, `hos`, `hcap`, `hlen`, `hargs`, `hex` as gen 19's `pt_map_refinesA`.

No named premise. No existing statement changed.
(Gen 22) `page_map_refinesA` is the corollary of **`page_map_refinesGA`** (post `PgMapRelGA`: `PgMapRelA` with the
lift's obligation `MapJA` at every arch state related at `Z.hw`, read by `page_map_jA` in `P3/VsMapJA`), and
`restart_setcapA` the corollary of `restart_setcapJA` (`P3/VsTabJA`); statements unchanged.

**Changed statement (gen 30, forced by ruling 01:13Z item 1):** `PgMapRelGA` takes the invoked slot `sl` and its
`MapJA` is `∃ asid va`, at `sl` and `frMapA (capAtA (L.mem s) sl) asid va` (the slot frame); `page_map_refinesGA`'s
post at `sl := cslotAddrA cte`. `page_map_refinesA`, `restart_setcapA` unchanged.
-/
import Fl4ProofsA64.P3.VsMapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Rights -/

theorem vmRO_litA : capability.VM_READ_ONLY = 2#u64 := by unfold capability.VM_READ_ONLY; rfl
theorem vmRW_litA : capability.VM_READ_WRITE = 3#u64 := by unfold capability.VM_READ_WRITE; rfl
theorem vmKO_litA : capability.VM_KERNEL_ONLY = 1#u64 := by unfold capability.VM_KERNEL_ONLY; rfl

theorem u64_ne_of_valA {r : U64} {n : Nat} (h : ¬ r.val = n) (c : U64) (hc : c.val = n) : r ≠ c :=
  fun e => h (by rw [e, hc])

/-- `rights_readable` is l4v's `AllowRead ∈ R`. -/
theorem rights_readableA (r : U64) :
    vspace.rights_readable r = ok (decide (Fl4SpecA64.Rights.allowRead ∈ vmRightsOfA r)) := by
  unfold vspace.rights_readable vmRightsOfA
  rw [vmRO_litA, vmRW_litA]
  by_cases h3 : r.val = 3
  · have e3 : r = 3#u64 := UScalar.eq_of_val_eq (by rw [h3]; rfl)
    rw [if_neg (by rw [e3]; decide), if_pos e3, if_pos h3]
    simp [Fl4SpecA64.vmReadWrite]
  · by_cases h2 : r.val = 2
    · have e2 : r = 2#u64 := UScalar.eq_of_val_eq (by rw [h2]; rfl)
      rw [if_pos e2, if_neg h3, if_pos h2]
      simp [Fl4SpecA64.vmReadOnly]
    · rw [if_neg (u64_ne_of_valA h2 _ rfl), if_neg (u64_ne_of_valA h3 _ rfl), if_neg h3, if_neg h2]
      simp [Fl4SpecA64.vmKernelOnly]

/-- **`mask_vm_rights` is l4v's** (module docstring). -/
theorem mask_vmA (rt : U64) (r : capability.Rights) :
    capability.mask_vm_rights rt r ⦃ vm => vmRightsOfA vm =
      Fl4SpecA64.maskVmRights (vmRightsOfA rt) (rightsOfA r.write r.read r.grant r.grant_reply) ⦄ := by
  unfold capability.mask_vm_rights
  rw [vmRO_litA, vmRW_litA, vmKO_litA]
  have n23 : (2#u64 : U64) ≠ 3#u64 := by decide
  have v1 : (1#u64 : U64).val = 1 := rfl
  have v2 : (2#u64 : U64).val = 2 := rfl
  have v3 : (3#u64 : U64).val = 3 := rfl
  by_cases h3 : rt.val = 3
  · have e3 : rt = 3#u64 := UScalar.eq_of_val_eq (by rw [h3]; rfl)
    subst e3
    rw [if_neg (Ne.symm n23), if_pos rfl]
    cases hr : r.read <;> cases hw : r.write <;>
      simp [hr, hw, v1, v2, v3, vmRightsOfA, Fl4SpecA64.maskVmRights, Fl4SpecA64.validateVmRights, rightsOfA,
        Fl4SpecA64.vmReadWrite, Fl4SpecA64.vmReadOnly, Fl4SpecA64.vmKernelOnly, WP.spec_ok]
  · by_cases h2 : rt.val = 2
    · have e2 : rt = 2#u64 := UScalar.eq_of_val_eq (by rw [h2]; rfl)
      subst e2
      rw [if_pos rfl]
      cases hr : r.read <;>
        simp [hr, n23, v1, v2, v3, vmRightsOfA, Fl4SpecA64.maskVmRights, Fl4SpecA64.validateVmRights, rightsOfA,
          Fl4SpecA64.vmReadWrite, Fl4SpecA64.vmReadOnly, Fl4SpecA64.vmKernelOnly, WP.spec_ok]
    · rw [if_neg (u64_ne_of_valA h2 _ rfl), if_neg (u64_ne_of_valA h3 _ rfl)]
      simp [h2, h3, v1, vmRightsOfA, Fl4SpecA64.maskVmRights, Fl4SpecA64.validateVmRights,
        Fl4SpecA64.vmKernelOnly, WP.spec_ok]

/-- AP[2:1] of a VM rights word (`ap_bits`). -/
def apNA (vm : U64) : Nat := if vm.val = 3 then 1 else if vm.val = 2 then 3 else 0

theorem apNA_cases (vm : U64) : apNA vm = 0 ∨ apNA vm = 1 ∨ apNA vm = 3 := by
  unfold apNA; split_ifs <;> simp

theorem ap_bits_eqA (vm : U64) : vspace.ap_bits vm = ok ⟨BitVec.ofNat 64 (apNA vm)⟩ := by
  unfold vspace.ap_bits apNA
  rw [vmRW_litA, vmRO_litA]
  by_cases h3 : vm.val = 3
  · rw [if_pos (UScalar.eq_of_val_eq (by rw [h3]; rfl) : vm = 3#u64), if_pos h3]; rfl
  · by_cases h2 : vm.val = 2
    · rw [if_neg (u64_ne_of_valA h3 _ rfl), if_pos (UScalar.eq_of_val_eq (by rw [h2]; rfl) : vm = 2#u64), if_neg h3,
        if_pos h2]; rfl
    · rw [if_neg (u64_ne_of_valA h3 _ rfl), if_neg (u64_ne_of_valA h2 _ rfl), if_neg h3, if_neg h2]; rfl

/-- The rights `rights_of` reads back from the AP bits `ap_bits vm` are `vm`'s. -/
theorem pteRights_apA {w vm : U64} (h : apA w = apNA vm) : pteRightsA w = vmRightsOfA vm := by
  unfold pteRightsA vmRightsOfA
  rw [h]
  unfold apNA
  by_cases h3 : vm.val = 3
  · simp [h3]
  · by_cases h2 : vm.val = 2
    · simp [h3, h2]
    · simp [h3, h2]

/-! ## The descriptor -/

/-- The flag bits of `make_user_page`'s descriptor (module docstring): `VALID` (and `TABLE_OR_PAGE` at the last
level), the MAIR index (`DEVICE_NGNRNE` = 1 for device memory), AP, inner shareability for normal memory, `AF`,
`nG`, `PXN`, and `UXN` when execute-never. -/
def mupCA (dv : Bool) (ap : Nat) (pg xn : Bool) : Nat :=
  (if pg then 3 else 1) ||| (if dv then 4 else 0) ||| ap * 64 ||| (if dv then 0 else 768) ||| 1024 ||| 2048 |||
    9007199254740992 ||| (if xn then 18014398509481984 else 0)

/-- The constant's bits (by evaluation). -/
theorem mupC_factsA (dv pg xn : Bool) {ap : Nat} (hap : ap = 0 ∨ ap = 1 ∨ ap = 3) :
    mupCA dv ap pg xn &&& 281474976706560 = 0 ∧ (mupCA dv ap pg xn).testBit 0 = true ∧
    (mupCA dv ap pg xn).testBit 1 = pg ∧ mupCA dv ap pg xn % 4096 / 64 % 4 = ap ∧
    mupCA dv ap pg xn % 4096 / 4 % 8 = (if dv then 1 else 0) ∧ (mupCA dv ap pg xn).testBit 54 = xn ∧
    mupCA dv ap pg xn < 2 ^ 64 := by
  rcases hap with rfl | rfl | rfl <;> cases dv <;> cases pg <;> cases xn <;> decide

theorem tbM_lowA {y : Nat} (hy : y % 4096 = 0) {i : Nat} (hi : i < 12) : y.testBit i = false := by
  have h := Nat.testBit_mod_two_pow y 12 i
  rw [show y % 2 ^ 12 = 0 by omega, Nat.zero_testBit] at h
  cases hb : y.testBit i
  · rfl
  · rw [hb] at h; simp [hi] at h

/-- The address bits of any word are page-aligned and below 2^48. -/
theorem landM_A (x : Nat) : (x &&& 281474976706560) % 4096 = 0 ∧ (x &&& 281474976706560) < 2 ^ 48 := by
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_right (by norm_num)⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (4096 : Nat) = 2 ^ 12 by norm_num, Nat.testBit_mod_two_pow, Nat.zero_testBit, Nat.testBit_and, tb_M i]
  by_cases hi : i < 12
  · have : ¬ 12 ≤ i := by omega
    simp [this]
  · simp [hi]

theorem orC_lowA {y C : Nat} (hy : y % 4096 = 0) : (y ||| C) % 4096 = C % 4096 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (4096 : Nat) = 2 ^ 12 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_or]
  by_cases hi : i < 12
  · rw [tbM_lowA hy hi]; simp
  · simp [hi]

theorem orC_hiA {y C : Nat} (hy : y < 2 ^ 48) {i : Nat} (hi : 48 ≤ i) : (y ||| C).testBit i = C.testBit i := by
  rw [Nat.testBit_or, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hi))]
  simp

theorem orC_MA {y C : Nat} (hy1 : y % 4096 = 0) (hy2 : y < 2 ^ 48) (hC : C &&& 281474976706560 = 0) :
    (y ||| C) &&& 281474976706560 = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hc := congrArg (fun n => n.testBit i) hC
  simp only [Nat.testBit_and, Nat.zero_testBit, tb_M i] at hc
  rw [Nat.testBit_and, Nat.testBit_or, tb_M i]
  by_cases hi : 12 ≤ i ∧ i < 48
  · have h1 : decide (12 ≤ i) = true := decide_eq_true hi.1
    have h2 : decide (i < 48) = true := decide_eq_true hi.2
    rw [h1, h2] at hc ⊢
    simp only [Bool.and_true] at hc ⊢
    rw [hc, Bool.or_false]
  · have hy : y.testBit i = false := by
      rcases Nat.lt_or_ge i 12 with h | h
      · exact tbM_lowA hy1 h
      · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hd : (decide (12 ≤ i) && decide (i < 48)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hd, hy]; simp

/-- **`make_user_page`'s value** (module docstring). -/
theorem mup_specA (paddr vm attr shift : U64) (cr : Bool) :
    vspace.make_user_page paddr vm cr attr shift ⦃ e => e.val = (paddr.val &&& 281474976706560) |||
      mupCA (!attr.bv.getLsbD 0) (apNA vm) (decide (shift = 12#u64)) (attr.bv.getLsbD 2 || !cr) ⦄ := by
  have hxn : vspace.exec_never attr cr = ok (attr.bv.getLsbD 2 || !cr) := by
    unfold vspace.exec_never
    simp only [lift, bind_ok]
    rw [and_pow_neA attr 2 (by decide) _ (by unfold fl4_abi.consts.arm_vm_attr.EXECUTE_NEVER; decide)]
    cases attr.bv.getLsbD 2 <;> cases cr <;> rfl
  have eN : vspace.ATTR_NORMAL = 0#u64 := by unfold vspace.ATTR_NORMAL; rfl
  have eD : vspace.ATTR_DEVICE_NGNRNE = 1#u64 := by unfold vspace.ATTR_DEVICE_NGNRNE; rfl
  have eA : vspace.D_ATTR_SHIFT = 2#u64 := by unfold vspace.D_ATTR_SHIFT; rfl
  have eP : vspace.D_AP_SHIFT = 6#u64 := by unfold vspace.D_AP_SHIFT; rfl
  have e12 : vspace.PAGE_BITS = 12#u64 := by unfold vspace.PAGE_BITS; rfl
  have sh2 : ∀ x : U64, x <<< (2#u64 : U64) = ok ⟨x.bv <<< 2⟩ := fun x => CapRt.shl_u64_eq x 2#u64 (by decide)
  have sh6 : ∀ x : U64, x <<< (6#u64 : U64) = ok ⟨x.bv <<< 6⟩ := fun x => CapRt.shl_u64_eq x 6#u64 (by decide)
  have hor : ∀ a b c : U64, (a ||| b) ||| c = a ||| (b ||| c) := fun a b c =>
    UScalar.eq_of_val_eq (by simp only [UScalar.val_or, Nat.lor_assoc])
  unfold vspace.make_user_page
  rw [hxn, bind_ok, ap_bits_eqA]
  simp only [eq_of_spec_fd P0.Consts.vspace.D_SH_INNER.spec, eq_of_spec_fd P0.Consts.vspace.D_VALID.spec,
    eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec, eq_of_spec_fd P0.Consts.vspace.D_AF.spec,
    eq_of_spec_fd P0.Consts.vspace.D_NG.spec, eq_of_spec_fd P0.Consts.vspace.D_PXN.spec,
    eq_of_spec_fd P0.Consts.vspace.D_UXN.spec, lift, bind_ok, eN, eD, eA, eP, e12, sh2, sh6]
  rw [and_pow_neA attr 0 (by decide) _ (by unfold fl4_abi.consts.arm_vm_attr.PAGE_CACHEABLE; decide)]
  have hap := apNA_cases vm
  generalize apNA vm = ap at hap ⊢
  generalize (attr.bv.getLsbD 2 || !cr) = xn
  generalize attr.bv.getLsbD 0 = b0
  by_cases hs : shift = 12#u64
  · simp only [hs, decide_true, ↓reduceIte]
    rcases hap with rfl | rfl | rfl <;> cases b0 <;> cases xn <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.not_false, Bool.not_true, hor]
       refine (WP.spec_ok _).2 ?_
       rw [UScalar.val_or, UScalar.val_and, Fl4ProofsA64.P0.Consts.vspace.ADDR_MASK.val_eq]
       congr 1)
    all_goals decide
  · simp only [hs, decide_false, ↓reduceIte]
    rcases hap with rfl | rfl | rfl <;> cases b0 <;> cases xn <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.not_false, Bool.not_true, hor]
       refine (WP.spec_ok _).2 ?_
       rw [UScalar.val_or, UScalar.val_and, Fl4ProofsA64.P0.Consts.vspace.ADDR_MASK.val_eq]
       congr 1)
    all_goals decide

/-- The fields of `make_user_page`'s descriptor (module docstring). -/
theorem mup_fieldsA {e paddr : U64} {dv pg xn : Bool} {ap : Nat} (hap : ap = 0 ∨ ap = 1 ∨ ap = 3)
    (he : e.val = (paddr.val &&& 281474976706560) ||| mupCA dv ap pg xn) :
    dBitA e 0 = true ∧ dBitA e 1 = pg ∧ (dAddrA e).val = paddr.val &&& 281474976706560 ∧ apA e = ap ∧
      attrIdxA e = (if dv then 1 else 0) ∧ dBitA e 54 = xn := by
  obtain ⟨hC, h0, h1, hapx, hidx, h54, -⟩ := mupC_factsA dv pg xn hap
  obtain ⟨hy1, hy2⟩ := landM_A paddr.val
  have hlow := orC_lowA (C := mupCA dv ap pg xn) hy1
  rw [← he] at hlow
  have tb : ∀ i, dBitA e i = e.val.testBit i := fun i => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tb, he, Nat.testBit_or, tbM_lowA hy1 (by norm_num), h0]; rfl
  · rw [tb, he, Nat.testBit_or, tbM_lowA hy1 (by norm_num), h1]; simp
  · show (e &&& 281474976706560#u64).val = _
    rw [UScalar.val_and, he, show (281474976706560#u64 : U64).val = 281474976706560 from rfl]
    exact orC_MA hy1 hy2 hC
  · unfold apA; rw [← hapx]; omega
  · unfold attrIdxA; rw [← hidx]; omega
  · rw [tb, he, orC_hiA hy2 (by norm_num), h54]

/-- The attributes of `make_user_page`'s descriptor are l4v's `make_user_pte` attributes (module docstring). -/
theorem attrs_mupA (attr : U64) (R : Fl4SpecA64.VMRights) {e : U64} {cr : Bool}
    (hcr : cr = decide (Fl4SpecA64.Rights.allowRead ∈ R)) (h54 : dBitA e 54 = (attr.bv.getLsbD 2 || !cr))
    (hidx : attrIdxA e = if (!attr.bv.getLsbD 0) then 1 else 0) :
    PteAttrsA e ((Fl4SpecA64.attribsFromWord attr.bv \ {Fl4SpecA64.VMAttribute.global}) \
      (if Fl4SpecA64.Rights.allowRead ∉ R then {Fl4SpecA64.VMAttribute.execute} else ∅)) where
  exec := by
    rw [h54, hcr]
    by_cases hr : Fl4SpecA64.Rights.allowRead ∈ R
    · simp [hr, Fl4SpecA64.attribsFromWord]
    · simp [hr, Fl4SpecA64.attribsFromWord]
  dev := by
    rw [hidx]
    cases hb : attr.bv.getLsbD 0 <;> simp [Fl4SpecA64.attribsFromWord, hb] <;> simpa using hb
  glob := by simp [Fl4SpecA64.attribsFromWord]

/-- A word aligned to `2^n` is kept by clearing its low `n` bits. -/
theorem and_not_maskA (x : BitVec 64) {n : Nat} (h : x.toNat % 2 ^ n = 0) :
    x &&& ~~~(BitVec.ofNat 64 (2 ^ n - 1)) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases hin : i < n
  · have hx : x.getLsbD i = false := by
      have e := Nat.testBit_mod_two_pow x.toNat n i
      rw [h, Nat.zero_testBit] at e
      simp only [hin, decide_true, Bool.true_and] at e
      exact e.symm
    rw [hx]; simp
  · simp [hin, hi]

/-- l4v's `addrFromPPtr` of FL4's shifted pointer is `paddr(p)`. -/
theorem addr_specA (p : U64) :
    Fl4SpecA64.addrFromPPtr (specPtr p) = (core.num.U64.wrapping_sub p layout.PPTR_BASE).bv := by
  rw [addrFromPPtr_specPtr]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  show (2 ^ 64 - 18446603336221196288 + p.bv.toNat) % 2 ^ 64 = (core.num.U64.wrapping_sub p layout.PPTR_BASE).val
  rw [ws_valA]
  have : p.bv.toNat = p.val := rfl
  omega

/-- **`make_user_page`'s descriptor against l4v's `make_user_pte`** (module docstring). -/
theorem pteRel_mupA {Tb : Set U64} {Lv : U64 → Nat} {k : Nat} (hk1 : 0 < k) (hk3 : k ≤ 3) {e paddr vm attr : U64}
    {cr : Bool} {R : Fl4SpecA64.VMRights} (hcr : cr = decide (Fl4SpecA64.Rights.allowRead ∈ R))
    (he : e.val = (paddr.val &&& 281474976706560) |||
      mupCA (!attr.bv.getLsbD 0) (apNA vm) (decide (k = 3)) (attr.bv.getLsbD 2 || !cr))
    (hal : paddr.val % 2 ^ shiftA k = 0) (hpa : paddr.val < 2 ^ 44) :
    PteRelA Tb Lv k e (.pagePTE paddr.bv (decide (k = 3)) ((Fl4SpecA64.attribsFromWord attr.bv \
      {Fl4SpecA64.VMAttribute.global}) \ (if Fl4SpecA64.Rights.allowRead ∉ R then {Fl4SpecA64.VMAttribute.execute}
        else ∅)) (vmRightsOfA vm)) := by
  obtain ⟨b0, b1, ha, hapx, hidx, h54⟩ := mup_fieldsA (apNA_cases vm) he
  have h12 : 12 ≤ shiftA k := by unfold shiftA; omega
  have hal12 : paddr.val % 4096 = 0 := by
    have hd : (4096 : Nat) ∣ 2 ^ shiftA k := by
      rw [show (4096 : Nat) = 2 ^ 12 by norm_num]; exact Nat.pow_dvd_pow 2 h12
    rw [← Nat.mod_mod_of_dvd paddr.val hd, hal, Nat.zero_mod]
  have hd : dAddrA e = paddr := UScalar.eq_of_val_eq (by rw [ha]; exact nat_and_M hal12 (by omega))
  refine ⟨hk1, hk3, b0, ?_, rfl, ?_, ?_, ?_, attrs_mupA attr R hcr h54 hidx⟩
  · rw [b1]; simp
  · unfold pageBaseA; rw [hd]; exact (and_not_maskA paddr.bv hal).symm
  · rw [hd]; omega
  · exact (pteRights_apA hapx).symm

/-! ## `install_page` -/

/-- **An arch flush chain ending in `P a'`** (module docstring): `ok (P a)`, or `invalidate_page` / `cache_op`
followed by such a chain from every arch state. -/
inductive FlA {A B : Type} (ar : machine.Arch A) (P : A → B) : A → Result B → Prop
  | ret (a : A) : FlA ar P a (ok (P a))
  | inv (a : A) (asid va : U64) (k : A → Result B) : (∀ a', FlA ar P a' (k a')) →
      FlA ar P a (Std.bind (ar.invalidate_page a asid va) k)
  | cache (a : A) (op root asid va n pa : U64) (k : A → Result B) : (∀ a', FlA ar P a' (k a')) →
      FlA ar P a (Std.bind (ar.cache_op a op root asid va n pa) k)

theorem FlA.bind {A B C : Type} {ar : machine.Arch A} {P : A → B} {Q : A → C} {a : A} {m : Result B}
    (h : FlA ar P a m) {g : B → Result C} (hg : ∀ a', g (P a') = ok (Q a')) : FlA ar Q a (Std.bind m g) := by
  induction h with
  | ret a => simp only [bind_ok, hg]; exact .ret a
  | inv a asid va k _ ih => simp only [Aeneas.Std.bind_assoc, bind_assoc_eq]; exact .inv a asid va _ ih
  | cache a op root asid va n pa k _ ih => simp only [Aeneas.Std.bind_assoc, bind_assoc_eq]; exact .cache a op root asid va n pa _ ih

/-- The flush after a descriptor write (`install_page`): none for device memory, else a clean-invalidate of the
frame when it is mapped uncached. -/
theorem flushA {A B : Type} {ar : machine.Arch A} {P : A → B} (a : A) (dev : Bool) (c : Prop) [Decidable c]
    (op root asid va n pa : U64) :
    FlA ar P a (Std.bind (if dev = true then ok a else if c then ar.cache_op a op root asid va n pa else ok a)
      fun a' => ok (P a')) := by
  by_cases hd : dev = true
  · simp only [hd, ↓reduceIte, bind_ok]; exact .ret a
  · by_cases hc : c
    · simp only [hd, hc, ↓reduceIte, Bool.false_eq_true]; exact .cache a op root asid va n pa _ fun a' => .ret a'
    · simp only [hd, hc, ↓reduceIte, Bool.false_eq_true, bind_ok]; exact .ret a

section inst
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **`install_page` writes the descriptor and flushes** (module docstring). -/
theorem install_pageA (ar : machine.Arch A) (s : S) (a : A) (lu : vspace.PtSlot) (e root asid vaddr : U64)
    (attr : U64) (hal : Aligned lu.slot) :
    ∃ s', L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧ (∀ b, Aligned b → L.mem s' b = L.mem (L.wr s lu.slot e) b) ∧
      ∀ f : vspace.FrameCap,
        FlA ar (fun a' => (s', a')) a (vspace.install_page st ar s a lu e root asid vaddr f attr false) := by
  have h63 : (lu.shift &&& 63#u64).val < 64 := by
    rw [and_maskA lu.shift 6 _ rfl]; exact Nat.mod_lt _ (by norm_num)
  have hbbm := eq_of_spec_fd P0.Consts.vspace.BBM_MASK.spec
  have hm2 : ∀ b, Aligned b → L.mem (L.wr (L.wr s lu.slot 0#u64) lu.slot e) b = L.mem (L.wr s lu.slot e) b := by
    intro b hb
    rw [L.mem_wr _ _ _ _ hal hb, L.mem_wr _ _ _ _ hal hb, L.mem_wr _ _ _ _ hal hb]
    split_ifs <;> rfl
  by_cases hpg : (if lu.shift = 12#u64 then decide ((L.mem s lu.slot &&& 3#u64) = 3#u64)
      else decide ((L.mem s lu.slot &&& 3#u64) = 1#u64)) = true
  · by_cases hb : ((L.mem s lu.slot ^^^ e) &&& 18419722475945327423#u64) = 0#u64
    · refine ⟨L.wr s lu.slot e, L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun _ _ => rfl, fun f => ?_⟩
      unfold vspace.install_page vspace.invalidate_mapping
      simp only [L.read_eq, bind_ok, is_page_eqA, hpg, ↓reduceIte, lift, hbbm, hb, L.write_eq]
      exact .inv a asid vaddr _ fun a' => .ret a'
    · refine ⟨L.wr (L.wr s lu.slot 0#u64) lu.slot e, by simp only [L.ksb_wr], by simp only [L.cpu_wr], hm2,
        fun f => ?_⟩
      have hpd : layout.paddr f.ptr = ok (core.num.U64.wrapping_sub f.ptr layout.PPTR_BASE) := rfl
      unfold vspace.install_page vspace.invalidate_mapping
      simp only [L.read_eq, bind_ok, is_page_eqA, hpg, ↓reduceIte, lift, hbbm, hb, L.write_eq,
        CapRt.shl_u64_eq 1#u64 _ h63, hpd]
      exact .inv a asid vaddr _ fun a1 => flushA (P := fun a' => (_, a')) a1 _ _ _ _ _ _ _ _
  · refine ⟨L.wr s lu.slot e, L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun _ _ => rfl, fun f => ?_⟩
    have hpd : layout.paddr f.ptr = ok (core.num.U64.wrapping_sub f.ptr layout.PPTR_BASE) := rfl
    unfold vspace.install_page vspace.invalidate_mapping
    simp only [L.read_eq, bind_ok, is_page_eqA, hpg, ↓reduceIte, Bool.false_eq_true, lift, L.write_eq,
      CapRt.shl_u64_eq 1#u64 _ h63, hpd]
    exact flushA (P := fun a' => (_, a')) a _ _ _ _ _ _ _ _

end inst

/-! ## The spec side -/

section spec
open Fl4Spec Fl4SpecA64

/-- l4v's `find_vspace_for_asid` and the root compare before a continuation `k` (module docstring). -/
def rootCmpA {β : Type} (pt : ObjRef) (asid : Asid) (k : SEMonad Unit β) : SEMonad Unit β := do
  let pt' ← lookupErrorOnFailure false <| findVspaceForAsid asid
  NonDetE.whenE (pt' ≠ pt) <| NonDetE.throwError (.invalidCapability 1)
  k

theorem ptTail_rootA (p : ObjRef) (t : PtType) (pt : ObjRef) (asid : Asid) (v : Data) (cte : CslotPtr) :
    ptTailA p t pt asid v cte = rootCmpA pt asid (ptRestA p t pt asid v cte) := rfl

/-- **l4v's `decode_fr_inv_map` after the root compare** (module docstring). -/
def frRestA (p : ObjRef) (R : VMRights) (pgsz : VMPageSize) (dev : Bool) (md : Option (Asid × VSpaceRef))
    (pt : ObjRef) (asid : Asid) (vaddr rightsMask attr : Data) (cte : CslotPtr) : SEMonad Unit ArchInvocation := do
  checkVpAlignment pgsz vaddr
  let pgBits ← NonDetE.returnOk (pageBitsForSize pgsz)
  match md with
  | some (asid', vaddr') => do
      NonDetE.whenE (asid' ≠ asid) <| NonDetE.throwError (.invalidCapability 1)
      NonDetE.whenE (vaddr' ≠ vaddr) <| NonDetE.throwError (.invalidArgument 0)
  | none => do
      let vtop ← NonDetE.returnOk (vaddr + mask (pageBitsForSize pgsz))
      NonDetE.whenE (vtop > userVtop) <| NonDetE.throwError (.invalidArgument 0)
  let (level, slot) ← NonDetE.liftE
    (NonDet.getsThe fun s : State Unit => ptLookupSlot pt vaddr (ptesOf s))
  NonDetE.unlessE (ptBitsLeft level = pgBits) <|
    NonDetE.throwError (.failedLookup false (.missingCapability (ptBitsLeft level)))
  let vmRights ← NonDetE.returnOk (maskVmRights R (dataToRights rightsMask))
  let attribs ← NonDetE.returnOk (attribsFromWord attr)
  let pte ← NonDetE.returnOk (makeUserPte (addrFromPPtr p) attribs vmRights R pgsz)
  NonDetE.returnOk <| .invokePage <|
    .pageMap (.frameCap p R pgsz dev (some (asid, vaddr))) cte (pte, slot, level)

/-- The mapped-address checks of `decode_fr_inv_map`: the ASID check, then the address / `user_vtop` check. -/
def frC1A (md : Option (Asid × VSpaceRef)) (asid : Asid) : Prop :=
  match md with
  | some (asid', _) => asid' ≠ asid
  | none => False

def frC2A (md : Option (Asid × VSpaceRef)) (vaddr : Data) (sz : VMPageSize) : Prop :=
  match md with
  | some (_, vaddr') => vaddr' ≠ vaddr
  | none => vaddr + mask (pageBitsForSize sz) > userVtop

theorem run_whenE_throwA {σ ε α : Type} {P : Prop} [Decidable P] (h : P) (e : ε) (s : σ) :
    (NonDetE.whenE P (NonDetE.throwError e : NonDetE σ ε Unit) >>= fun _ => (show NonDetE σ ε α from
      NonDetE.throwError e)).run s = ({(.error e, s)}, False) := by
  simp only [NonDetE.whenE, h, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]; rfl

/-- **The run of `frRestA` at a found slot** (module docstring). -/
theorem frRest_runA {p : ObjRef} {R : VMRights} {sz : VMPageSize} {dev : Bool} {md : Option (Asid × VSpaceRef)}
    {pt : ObjRef} {asid : Asid} {v rm at' : Data} {cte : CslotPtr} {σ : State Unit} {lv : VmLevel} {sl : ObjRef}
    (hL : ptLookupSlot pt v (ptesOf σ) = some (lv, sl)) :
    (frRestA p R sz dev md pt asid v rm at' cte).run σ =
      if ¬ isAligned v (pageBitsForSize sz) then ({(.error .alignmentError, σ)}, False)
      else if frC1A md asid then ({(.error (.invalidCapability 1), σ)}, False)
      else if frC2A md v sz then ({(.error (.invalidArgument 0), σ)}, False)
      else if ¬ ptBitsLeft lv = pageBitsForSize sz then
        ({(.error (.failedLookup false (.missingCapability (ptBitsLeft lv))), σ)}, False)
      else ({(.ok (.invokePage (.pageMap (.frameCap p R sz dev (some (asid, v))) cte
        (makeUserPte (addrFromPPtr p) (attribsFromWord at') (maskVmRights R (dataToRights rm)) R sz, sl, lv))), σ)},
        False) := by
  unfold frRestA checkVpAlignment
  by_cases ha : isAligned v (pageBitsForSize sz)
  swap
  · rw [if_pos ha, run_bind_errorA (unlessE_negA ha _ σ)]
  rw [if_neg (not_not.2 ha), run_bind_okA (unlessE_posA ha _ σ)]
  simp only [NonDetE.returnOk, ndE_pure_bindA]
  cases md
  case' some x =>
    obtain ⟨a', v'⟩ := x
    simp only [frC1A, frC2A]
    by_cases h1 : a' = asid
    swap
    · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte, NonDetE.whenE, NonDetE.throwError, ndE_throw_bindA]
      rfl
    subst a'
    by_cases h2 : v' = v
    swap
    · simp only [h2, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, NonDetE.whenE, NonDetE.throwError,
        ndE_throw_bindA, ndE_pure_bindA]
      rfl
    subst v'
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, NonDetE.whenE, ndE_pure_bindA]
  case' none =>
    simp only [frC1A, frC2A, ndE_pure_bindA, ↓reduceIte]
    by_cases h2 : v + mask (pageBitsForSize sz) > userVtop
    · simp only [h2, ↓reduceIte, NonDetE.whenE, NonDetE.throwError, ndE_throw_bindA]
      rfl
    simp only [h2, ↓reduceIte, NonDetE.whenE, ndE_pure_bindA]
  all_goals
    rw [lfA_run_getsThe_bind (f := fun s : State Unit => ptLookupSlot pt v (ptesOf s)) (s := σ) hL]
    dsimp only
    by_cases h3 : ptBitsLeft lv = pageBitsForSize sz
    · rw [run_bind_okA (unlessE_posA h3 _ σ)]
      simp only [h3, not_true_eq_false, ↓reduceIte, ndE_pure_bindA]
      rfl
    · rw [run_bind_errorA (unlessE_negA h3 _ σ)]
      simp only [h3, not_false_eq_true, ↓reduceIte]

theorem frInv_mapA {lbl : Data} (hl : invocationType lbl = .archInvocationLabel .armPageMap) (args : List Data)
    (cte : CslotPtr) (cap : ArchCap) (exs : List (Cap × CslotPtr)) :
    decodeFrameInvocation (Z := Unit) lbl args cte cap exs = decodeFrInvMap lbl args cte cap exs := by
  unfold decodeFrameInvocation
  rw [if_pos hl]

theorem frDec_truncA (lbl : Data) (args : List Data) (cte : CslotPtr) (p : ObjRef) (R : VMRights)
    (sz : VMPageSize) (dev : Bool) (md : Option (Asid × VSpaceRef)) (exs : List (Cap × CslotPtr)) (σ : State Unit)
    (h : ¬ (args.length > 2 ∧ exs.length > 0)) :
    (decodeFrInvMap (Z := Unit) lbl args cte (.frameCap p R sz dev md) exs).run σ =
      ({(.error .truncatedMessage, σ)}, False) := by
  simp only [decodeFrInvMap, if_neg h]; rfl

theorem frDec_noRootA (lbl v a1 a2 : Data) (r : List Data) (cte : CslotPtr) (p : ObjRef) (R : VMRights)
    (sz : VMPageSize) (dev : Bool) (md : Option (Asid × VSpaceRef)) (vc : Cap) (sl : CslotPtr)
    (rest : List (Cap × CslotPtr)) (σ : State Unit)
    (hv : ∀ pt asid x, vc ≠ .archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, x)))) :
    (decodeFrInvMap (Z := Unit) lbl (v :: a1 :: a2 :: r) cte (.frameCap p R sz dev md) ((vc, sl) :: rest)).run σ =
      ({(.error (.invalidCapability 1), σ)}, False) := by
  simp only [decodeFrInvMap, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, and_self,
    ↓reduceIte, List.getElem?_cons_zero, the, checkRoot_noA hv, NonDetE.throwError, ndE_throw_bindA]
  rfl

theorem frDec_bodyA (lbl v a1 a2 : Data) (r : List Data) (cte : CslotPtr) (p : ObjRef) (R : VMRights)
    (sz : VMPageSize) (dev : Bool) (md : Option (Asid × VSpaceRef)) (pt : ObjRef) (asid : Asid) (x : VSpaceRef)
    (sl : CslotPtr) (rest : List (Cap × CslotPtr)) (σ : State Unit) :
    (decodeFrInvMap (Z := Unit) lbl (v :: a1 :: a2 :: r) cte (.frameCap p R sz dev md)
      ((.archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, x))), sl) :: rest)).run σ =
      (rootCmpA pt asid (frRestA p R sz dev md pt asid v a1 a2 cte)).run σ := by
  simp only [decodeFrInvMap, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, and_self,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, the, checkVspaceRoot, NonDetE.returnOk,
    ndE_pure_bindA, rootCmpA, frRestA]
  try rfl

/-- **An outcome of `perform_pg_inv_map`** (module docstring): after the old entry's read, the cap write and the
store, only machine-state steps. -/
theorem perfPgMap_memA {σ1 σ2 σ3 : State Unit} {cap : ArchCap} {cte : CslotPtr} {pte old : PTE} {sl : ObjRef}
    {lv : VmLevel} {asid : Asid} {v : VSpaceRef} (hmd : cap.acapMapData = some (asid, v))
    (h1 : getPte (Z := Unit) (levelType lv) sl σ1 = ({(old, σ1)}, False))
    (h2 : ((), σ2) ∈ (setCap (Z := Unit) (.archObjectCap cap) cte σ1).1)
    (h3 : storePte (Z := Unit) (levelType lv) sl pte σ2 = ({((), σ3)}, False)) :
    ∃ σ', (([] : List Data), σ') ∈ (performPageInvocation (Z := Unit) (.pageMap cap cte (pte, sl, lv)) σ1).1 ∧
      MsA σ3 σ' := by
  obtain ⟨-, ⟨⟨⟨⟩, σ4⟩, h4⟩, h4m⟩ := doMachineOp_okA (mop := cleanByVA_PoU sl (addrFromPPtr sl))
    (machineOpLift_okA _) σ3
  have hm4 : MsA σ3 σ4 := h4m _ h4
  have hg : (old, σ1) ∈ (getPte (Z := Unit) (levelType lv) sl σ1).1 := by rw [h1]; exact Set.mem_singleton _
  have hs : ((), σ3) ∈ (storePte (Z := Unit) (levelType lv) sl pte σ2).1 := by rw [h3]; exact Set.mem_singleton _
  by_cases ho : old ≠ .invalidPTE
  · obtain ⟨-, ⟨⟨⟨⟩, σ5⟩, h5⟩, h5m⟩ := invTlbVa_okA asid v σ4
    refine ⟨σ5, ?_, msA_trans _ _ _ hm4 (h5m _ h5)⟩
    simp only [performPageInvocation, performPgInvMap, nd_bind_applyA, Set.mem_setOf_eq]
    refine ⟨((), σ5), ⟨(old, σ1), hg, ((), σ2), h2, ((), σ3), hs, ((), σ4), h4, ?_⟩, Set.mem_singleton _⟩
    simp only [NonDet.when, hmd, NonDet.assertOpt]
    rw [if_pos ho]
    show ((), σ5) ∈ ((NonDet.pure (asid, v) >>= fun x => invalidateTlbByAsidVa (Z := Unit) x.1 x.2) σ4).1
    rw [nd_bind_applyA]
    exact ⟨((asid, v), σ4), Set.mem_singleton _, h5⟩
  · refine ⟨σ4, ?_, hm4⟩
    simp only [performPageInvocation, performPgInvMap, nd_bind_applyA, Set.mem_setOf_eq]
    refine ⟨((), σ4), ⟨(old, σ1), hg, ((), σ2), h2, ((), σ3), hs, ((), σ4), h4, ?_⟩, Set.mem_singleton _⟩
    simp only [NonDet.when, ho, ↓reduceIte]
    exact Set.mem_singleton _

end spec

/-! ## The root check for any continuation -/

section chk
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : Fl4SpecA64.State Unit}

/-- What `check_vspace` of a mapped `Pml4` cap says against l4v's root compare before `k` (module docstring). -/
def ChkGA {β : Type} (Tb : Set U64) (Lv : U64 → Nat) (σ : Fl4SpecA64.State Unit) (r asid : U64)
    (k : Fl4SpecA64.SEMonad Unit β) : core.result.Result (U64 × U64) error.Exc → Prop
  | .Ok x => x = (r, asid) ∧ r ∈ Tb ∧ Lv r = 0 ∧ asid ≠ 0#u64 ∧
      (rootCmpA (specPtr r) (asidOfA asid) k).run σ = k.run σ ∧
      Fl4SpecA64.vspaceForAsid (asidOfA asid) σ = some (specPtr r)
  | .Err e => ∃ e', (rootCmpA (specPtr r) (asidOfA asid) k).run σ = ({(.error e', σ)}, False) ∧ VsErrRelA e e'

/-- **`check_vspace` against l4v's root compare, for any continuation** (module docstring). -/
theorem check_vspaceGA {β : Type} {s : S} (hR : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {r asid : U64} (h16 : asid.val < 65536) (k : Fl4SpecA64.SEMonad Unit β) :
    vspace.check_vspace st s (.Pml4 r true asid) 1#u64 ⦃ res => ChkGA Tb Lv σ r asid k res ⦄ := by
  simp only [vspace.check_vspace, ↓reduceIte, vspace.find_vspace_for_asid]
  refine WP.spec_bind (WP.spec_and (find_asid_findA hR hX h16) (find_asid_tbA hR h16)) fun res ⟨hf, ht⟩ => ?_
  rcases res with w | e
  · obtain ⟨hv, hk⟩ := hf
    have hrun := lefo_okA (findVs_runA hv hk)
    by_cases hw : w = r
    · subst hw
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hne : asid ≠ 0#u64 := by
        intro h
        subst asid
        change Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 0) σ = _ at hv
        rw [vspaceForAsid_zeroA] at hv
        cases hv
      refine (WP.spec_ok _).2 ⟨rfl, ht.1, ht.2, hne, ?_, hv⟩
      unfold rootCmpA asidOfA
      rw [run_bind_okA hrun]
      exact run_bind_okA (run_whenE_falseA (by simp) _ _) _
    · have hne : specPtr w ≠ specPtr r := fun e => hw (specPtr_inj e)
      simp only [show (w != r) = true by simpa using hw, ↓reduceIte, error.invalid_cap]
      refine (WP.spec_ok _).2 ⟨.invalidCapability 1, ?_, Or.inr ⟨1#u64, rfl, rfl⟩⟩
      unfold rootCmpA asidOfA
      rw [run_bind_okA hrun]
      simp only [Fl4Spec.NonDetE.whenE, hne, ne_eq, not_false_eq_true, ↓reduceIte, Fl4Spec.NonDetE.throwError,
        ndE_throw_bindA]
      rfl
  · have he : e = .InvalidRoot := ht
    subst he
    refine (WP.spec_ok _).2 ⟨.failedLookup false .invalidRoot, ?_, Or.inl ⟨rfl, trivial⟩⟩
    unfold rootCmpA
    rw [run_bind_errorA (lefo_errA (m := Fl4SpecA64.findVspaceForAsid (asidOfA asid)) (findVs_errA hf))]

end chk

/-! ## FL4's words of the map -/

theorem aligned_iffA (v : U64) {n : Nat} (hn : n < 64) :
    Fl4SpecA64.isAligned v.bv n ↔ (v &&& (⟨BitVec.ofNat 64 (2 ^ n - 1)⟩ : U64)) = 0#u64 := by
  have hk : (⟨BitVec.ofNat 64 (2 ^ n - 1)⟩ : U64).val = 2 ^ n - 1 := by
    show (BitVec.ofNat 64 (2 ^ n - 1)).toNat = _
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hn
    omega
  have h1 := and_maskA v n _ hk
  unfold Fl4SpecA64.isAligned
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h; apply UScalar.eq_of_val_eq; rw [h1]; exact h
  · intro h; have := congrArg UScalar.val h; rw [h1] at this; exact this

theorem psA_63A (sz : capability.FrameSize) : (psA sz &&& 63#u64) = psA sz := by cases sz <;> decide

theorem mask_szA (sz : capability.FrameSize) :
    (Fl4SpecA64.mask (Fl4SpecA64.pageBitsForSize (frameSizeOfA sz)) : BitVec 64) =
      BitVec.ofNat 64 (2 ^ (psA sz).val - 1) := by
  cases sz <;> decide

/-- An address aligned to a frame size does not wrap at its last byte. -/
theorem last_valA (v : U64) (sz : capability.FrameSize) (h : v.val % 2 ^ (psA sz).val = 0) :
    (wa v ⟨BitVec.ofNat 64 (2 ^ (psA sz).val - 1)⟩).val = v.val + (2 ^ (psA sz).val - 1) := by
  rw [wa_valm]
  have hv : v.val < 2 ^ 64 := v.bv.isLt
  have hk : (⟨BitVec.ofNat 64 (2 ^ (psA sz).val - 1)⟩ : U64).val = 2 ^ (psA sz).val - 1 := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat]
    rcases psA_valA sz with e | e | e <;> rw [e] <;> norm_num
  rw [hk]
  rcases psA_valA sz with e | e | e <;> rw [e] at h ⊢ <;> norm_num at h ⊢ <;> omega

theorem asidOf_injA {x y : U64} (hx : x.val < 2 ^ 16) (hy : y.val < 2 ^ 16) (h : asidOfA x = asidOfA y) : x = y := by
  apply UScalar.eq_of_val_eq
  have := congrArg BitVec.toNat h
  simp only [asidOfA, BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- **The invoked frame's placement** (decode-site hypothesis, module docstring). -/
structure FrPlA (sz : capability.FrameSize) (fp : U64) (mp : Bool) (asid0 : U64) : Prop where
  al : (core.num.U64.wrapping_sub fp layout.PPTR_BASE).val % 2 ^ (psA sz).val = 0
  pa : (core.num.U64.wrapping_sub fp layout.PPTR_BASE).val < 2 ^ 44
  mz : mp = true ↔ asid0 ≠ 0#u64

/-! ## The restart and the cap write -/

section top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The caller's restart and the in-place cap write** (module docstring). -/
theorem restart_setcapA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {sp : U64}
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra sp) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    {c : capability.Cap} {sc : Fl4SpecA64.Cap} (hEnc : CapRt.EncWf c) (hca : CapRelA c sc)
    (hrt : RootSetA (capAtA (L.mem s) (cslotAddrA cte)) c := by root_nr)
    (hpt : PtSetE Z.th (L.mem s) (cslotAddrA cte) c := by pt_nr) :
    ∃ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      obj.Slot.set_cap st (cslotAddrA cte) (L.wr s (stA (L.curW s)) sched.TS_RESTART) c = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.setCap (Z := Unit) sc cte (stUpdA σ σ.curThread x .restart)).1 ∧
      SpecSlotA (stUpdA σ σ.curThread x .restart) σ2 ∧ L.ksb s2 = L.ksb s ∧
      VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s2) (L.ksb s2) σ2 := by
  obtain ⟨x, s2, σ2, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
    restart_setcapJA E ⟨⟨_, _, _, _, P⟩, Y, hrun, hcur, hvs, hvc, hsub⟩ cte hab hos hEnc hca hrt hpt
  exact ⟨x, s2, σ2, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ## The refinement -/

/-- **The outcome of the page map against the spec decode's run `D` at `σ`** (module docstring; x86
`frame_map_rel`'s post, the VSpace part). -/
def PgMapRelA (ar : machine.Arch A) (Z : XSetsA) (σ : Fl4SpecA64.State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.ArchInvocation × Fl4SpecA64.State Unit) × Prop)
    (s : S) (a : A) (r : Result (core.result.Result Unit error.Exc × S × A)) : Prop :=
  (∃ e e', r = ok (.Err e, s, a) ∧ D = ({(.error e', σ)}, False) ∧ VsErrRelA e e') ∨
  ∃ s', FlA ar (fun a' => ((.Ok () : core.result.Result Unit error.Exc), s', a')) a r ∧
    ∃ iv, D = ({(.ok (.invokePage iv), σ)}, False) ∧ ∃ σ1,
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ ∃ σ',
        (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performPageInvocation (Z := Unit) iv σ1).1 ∧
        VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s') (L.ksb s') σ'

/-- (gen 22) **`PgMapRelA` with the lift's obligation** (`MapJA`, `P3/VsTabJA`, at every arch state related at
`Z.hw`): the post `page_map_refinesGA` proves, `page_map_refinesA` / `page_map_jA` read. -/
def PgMapRelGA (ar : machine.Arch A) (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (sl : U64)
    (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.ArchInvocation × Fl4SpecA64.State Unit) × Prop)
    (s : S) (a : A) (r : Result (core.result.Result Unit error.Exc × S × A)) : Prop :=
  (∃ e e', r = ok (.Err e, s, a) ∧ D = ({(.error e', σ)}, False) ∧ VsErrRelA e e') ∨
  ∃ s', FlA ar (fun a' => ((.Ok () : core.result.Result Unit error.Exc), s', a')) a r ∧
    ∃ iv, D = ({(.ok (.invokePage iv), σ)}, False) ∧ ∃ σ1,
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ ∃ σ',
        (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performPageInvocation (Z := Unit) iv σ1).1 ∧
        VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s') (L.ksb s') σ' ∧ ∃ asid va,
        ∀ a', AR a' Z.hw → MapJA (L := L) AR Z OS m s True Z s' a' σ' sl (frMapA (capAtA (L.mem s) sl) asid va)

theorem PgMapRelGA.weakA {ar : machine.Arch A} {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {sl : U64}
    {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit}
    {D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.ArchInvocation × Fl4SpecA64.State Unit) × Prop}
    {s : S} {a : A} {r : Result (core.result.Result Unit error.Exc × S × A)}
    (h : PgMapRelGA (L := L) ar AR Z OS sl m σ D s a r) : PgMapRelA (L := L) ar Z σ D s a r :=
  h.imp_right fun ⟨s', h1, iv, h2, σ1, h3, σ', h4, h5, _⟩ => ⟨s', h1, iv, h2, σ1, h3, σ', h4, h5⟩

set_option maxHeartbeats 4000000 in
/-- **Stage-1 `ARMPageMap` refines l4v** (module docstring; x86 `frame_map_rel`). -/
theorem page_map_refinesGA (ar : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    {fp asid0 va0 rt : U64} {sz : capability.FrameSize} {dev mp : Bool}
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp false asid0 va0)
    (FP : FrPlA sz fp mp asid0)
    (slbl : Fl4SpecA64.Data) (hl : Fl4SpecA64.invocationType slbl = .archInvocationLabel .armPageMap)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x) (call : Bool)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid) :
    PgMapRelGA (L := L) ar AR Z OS (cslotAddrA cte) m σ ((Fl4SpecA64.decodeFrameInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid0 va0)) exs).run σ) s a
      (vspace.decode_frame st ar s a fl4_abi.label.ARMPageMap length (cslotAddrA cte)
        (.Frame fp sz rt dev mp false asid0 va0) call buf extra) := by
  rw [frInv_mapA hl]
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  -- the invoked cap's facts
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA E.j.1.st hab
  rw [hcap] at hrel0
  obtain ⟨⟨hr1, hr3, ⟨h16a, -⟩, hov⟩, -⟩ := hrel0
  have hEnc0 : CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
  rw [hcap] at hEnc0
  obtain ⟨hcanP, -, -, hcanV⟩ := hEnc0
  unfold vspace.decode_frame vspace.decode_page_map
  simp only [vspace.as_frame, hct, bind_ok, eq_self_iff_true, ↓reduceIte, extra0_eqA hx0]
  rcases hex with ⟨rfl, hnil⟩ | ⟨hx0n, -, vc', vrest, hvc', hmap⟩
  · have he : exs = [] := List.map_eq_nil_iff.1 hnil
    subst he
    simp only [↓reduceIte, error.truncated, bind_ok]
    exact Or.inl ⟨_, .truncatedMessage, rfl, frDec_truncA _ _ _ _ _ _ _ _ _ σ (fun ⟨_, h⟩ => by simp at h),
      Or.inl trivial⟩
  rw [if_neg hx0n]
  obtain ⟨⟨vc'', xsl⟩, rest, rfl⟩ : ∃ e rest, exs = e :: rest := by
    cases exs with
    | nil => simp at hmap
    | cons e rest => exact ⟨e, rest, rfl⟩
  simp only [List.map_cons, List.cons.injEq] at hmap
  obtain ⟨rfl, -⟩ := hmap
  dsimp only
  by_cases h3 : length >= 3#u64
  swap
  · rw [if_neg h3]
    simp only [error.truncated, bind_ok]
    refine Or.inl ⟨_, .truncatedMessage, rfl, frDec_truncA _ _ _ _ _ _ _ _ _ σ (fun ⟨h, _⟩ => h3 ?_),
      Or.inl trivial⟩
    simp only [List.length_map] at h
    scalar_tac
  rw [if_pos h3]
  have h3' : 3 ≤ args.length := by
    have : 3 ≤ length.val := by scalar_tac
    omega
  obtain ⟨a0, a1, a2, r', rfl⟩ : ∃ a0 a1 a2 r', args = a0 :: a1 :: a2 :: r' := by
    match args, h3' with
    | a0 :: a1 :: a2 :: r', _ => exact ⟨_, _, _, _, rfl⟩
  simp only [List.map_cons]
  obtain ⟨vm, hvm, hvmr⟩ := spec_ex_fd (mask_vmA rt (rightsWA a1))
  rw [hargs 0#u64 a0 rfl, hargs 1#u64 a1 rfl, hargs 2#u64 a2 rfl]
  simp only [bind_ok, from_word_eqA, hvm, capA_eq]
  simp only [capAtA_eq] at hvc' hS1 hHi
  generalize capA st s x0 = vc at hvc' hS1 hHi ⊢
  have nonroot : ∀ (vc : capability.Cap), CapRelA vc vc'' → (∀ r asid, vc ≠ .Pml4 r true asid) →
      (∀ p l mp asid va, vc ≠ .Ept p l mp asid va) → (∀ p mp asid, vc ≠ .HighVSpace p mp asid) →
      (Fl4SpecA64.decodeFrInvMap (Z := Unit) slbl (a0.bv :: a1.bv :: a2.bv :: List.map UScalar.bv r') cte
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid0 va0))
        ((vc'', xsl) :: rest)).run σ = ({(.error (.invalidCapability 1), σ)}, False) := fun vc hr h1 h2 h3 => by
    exact frDec_noRootA _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ (by
      cases vc with
      | PageTable p m asid va =>
        cases m
        · rw [← hr.2]; exact absCap_noRootA h1 h2 h3
        · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp hr.2; intro _ _ _ h; cases h
      | _ => rw [← hr.2]; exact absCap_noRootA h1 h2 h3)
  have errNR : VsErrRelA (.Sys (.InvalidCapability 1#u64)) (.invalidCapability 1) := Or.inr ⟨1#u64, rfl, rfl⟩
  cases vc with
  | Ept p l mp' asid va => exact absurd rfl (hS1 p l mp' asid va)
  | HighVSpace p mp' asid => exact absurd rfl (hHi p mp' asid)
  | Pml4 r0 mr asid1 =>
    cases mr
    · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, vspace.check_vspace, error.invalid_cap,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok, ite_self]
      exact Or.inl ⟨_, _, rfl, nonroot _ hvc' (by simp) (by simp) (by simp), errNR⟩
    -- the main path: a mapped Stage-1 root cap
    have hwf : asid1.val < 2 ^ 16 := hvc'.1
    have hvc2 : vc'' = .archObjectCap (.pageTableCap (specPtr r0) .vsRootPtT
        (some (asidOfA asid1, (0#u64 : U64).bv))) := hvc'.2.symm
    subst hvc2
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [frDec_bodyA]
    have h16 : asid1.val < 65536 := lt_of_lt_of_eq hwf (by norm_num)
    have R := E.j.1.vs
    obtain ⟨res, hres, hpost⟩ := spec_ex_fd (check_vspaceGA R E.j.2.2.1.obj (r := r0) h16
      (frRestA (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid0 va0) (specPtr r0)
        (asidOfA asid1) a0.bv a1.bv a2.bv cte))
    rw [hres]
    rcases res with ⟨rr, aa⟩ | e
    swap
    · obtain ⟨e', he', hrel⟩ := hpost
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok, ite_self, Bool.false_eq_true, ↓reduceIte]
      exact Or.inl ⟨_, _, rfl, he', hrel⟩
    obtain ⟨he, hrT, hrL, hasid1, hrun', hvRoot⟩ := hpost
    simp only [Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    subst rr
    subst aa
    rw [hrun']
    have hps := psA_valA sz
    have hs64 : (psA sz).val < 64 := by omega
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, page_shift_eqA, psA_63A, uncurry_apply_pair,
      Aeneas.Std.uncurry, lift, CapRt.shl_u64_eq 1#u64 (psA sz) hs64, ws1A (psA sz) hs64]
    -- the lookup, at the spec's level
    obtain ⟨lu, hlu, p, hp, l, hl3, hsh, hlv, hsl, -, hLs, -⟩ :=
      spec_ex_fd (lookup_pt_slotA R hrT hrL (vsReachA_of_vspaceForAsid R E.j.2.2.1.obj hrT hvRoot) a0)
    rw [frRest_runA hLs, pbfs_eqA]
    -- the alignment
    by_cases hal0 : (a0 &&& (⟨BitVec.ofNat 64 (2 ^ (psA sz).val - 1)⟩ : U64)) = 0#u64
    swap
    · have hna : ¬ Fl4SpecA64.isAligned a0.bv (psA sz).val := fun h => hal0 ((aligned_iffA a0 hs64).1 h)
      simp only [hal0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ite_self]
      rw [if_pos hna]
      exact Or.inl ⟨_, _, rfl, rfl, Or.inl trivial⟩
    have halg : Fl4SpecA64.isAligned a0.bv (psA sz).val := (aligned_iffA a0 hs64).2 hal0
    have hamod : a0.val % 2 ^ (psA sz).val = 0 := by
      have := congrArg UScalar.val hal0
      rw [and_maskA a0 (psA sz).val _ (by
        show (BitVec.ofNat 64 _).toNat = _
        rw [BitVec.toNat_ofNat]
        rcases hps with e | e | e <;> rw [e] <;> norm_num)] at this
      exact this
    simp only [hal0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [if_neg (not_not.2 halg)]
    by_cases hz : asid0 = 0#u64
    case' pos =>
      have hmp : mp = false := by
        cases mp
        · rfl
        · exact absurd hz (FP.mz.1 rfl)
      subst hmp
      simp only [show (asid0 != 0#u64) = false by simp [hz], Bool.false_eq_true, ↓reduceIte]
      have hlast := last_valA a0 sz hamod
      have hc1 : ¬ frC1A (mapDataA false asid0 va0) (asidOfA asid1) := fun h => h
      have hc2iff : frC2A (mapDataA false asid0 va0) a0.bv (frameSizeOfA sz) ↔
          wa a0 ⟨BitVec.ofNat 64 (2 ^ (psA sz).val - 1)⟩ > fl4_abi.consts.USER_TOP := by
        show (a0.bv + Fl4SpecA64.mask (Fl4SpecA64.pageBitsForSize (frameSizeOfA sz)) > Fl4SpecA64.userVtop) ↔ _
        rw [mask_szA]; exact top_iffA _
      rw [if_neg hc1]
      by_cases htop : wa a0 ⟨BitVec.ofNat 64 (2 ^ (psA sz).val - 1)⟩ > fl4_abi.consts.USER_TOP
      · rw [if_pos htop, if_pos (hc2iff.2 htop)]
        simp only [error.invalid_arg, bind_ok]
        exact Or.inl ⟨_, _, rfl, rfl, Or.inl rfl⟩
      have hnl : ¬ wa a0 ⟨BitVec.ofNat 64 (2 ^ (psA sz).val - 1)⟩ < a0 := by
        intro h; have h' : (wa a0 ⟨BitVec.ofNat 64 (2 ^ (psA sz).val - 1)⟩).val < a0.val := h
        rw [hlast] at h'; omega
      rw [if_neg htop, if_neg hnl]
      have hc2 : ¬ frC2A (mapDataA false asid0 va0) a0.bv (frameSizeOfA sz) := fun h => htop (hc2iff.1 h)
      have hcan : CapRt.Canonical a0 := by
        have hU : fl4_abi.consts.USER_TOP.val = 140737488355327 := by unfold fl4_abi.consts.USER_TOP; rfl
        have : ¬ fl4_abi.consts.USER_TOP.val < (wa a0 ⟨BitVec.ofNat 64 (2 ^ (psA sz).val - 1)⟩).val := htop
        rw [hlast, hU] at this
        exact canon_ltA (by omega)
      have hva : VaOkE a0 := by
        have hU : fl4_abi.consts.USER_TOP.val = 140737488355327 := by unfold fl4_abi.consts.USER_TOP; rfl
        have : ¬ fl4_abi.consts.USER_TOP.val < (wa a0 ⟨BitVec.ofNat 64 (2 ^ (psA sz).val - 1)⟩).val := htop
        rw [hlast, hU] at this
        exact Or.inl (by omega)
      rw [if_neg hc2]
    case' neg =>
      have hmp : mp = true := FP.mz.2 hz
      subst hmp
      simp only [show (asid0 != 0#u64) = true by simpa using hz, ↓reduceIte, Bool.false_eq_true]
      by_cases ha1 : asid0 = asid1
      swap
      · have hc1 : frC1A (mapDataA true asid0 va0) (asidOfA asid1) :=
          show asidOfA asid0 ≠ asidOfA asid1 from fun e => ha1 (asidOf_injA h16a hwf e)
        simp only [show (asid0 != asid1) = true by simpa using ha1, ↓reduceIte, error.invalid_cap, bind_ok]
        rw [if_pos hc1]
        exact Or.inl ⟨_, _, rfl, rfl, errNR⟩
      subst asid0
      have hc1 : ¬ frC1A (mapDataA true asid1 va0) (asidOfA asid1) := fun h => h rfl
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg hc1]
      by_cases hva : va0 = a0
      swap
      · have hc2 : frC2A (mapDataA true asid1 va0) a0.bv (frameSizeOfA sz) :=
          show va0.bv ≠ a0.bv from fun e => hva (UScalar.eq_of_val_eq (congrArg BitVec.toNat e))
        simp only [show (va0 != a0) = true by simpa using hva, ↓reduceIte, error.invalid_arg, bind_ok]
        rw [if_pos hc2]
        exact Or.inl ⟨_, _, rfl, rfl, Or.inl rfl⟩
      subst va0
      have hc2 : ¬ frC2A (mapDataA true asid1 a0) a0.bv (frameSizeOfA sz) := fun h => h rfl
      have hcan : CapRt.Canonical a0 := hcanV
      have hva : VaOkE a0 := by
        have h := E.j.1.cv _ (hab.isSlot E.j.1.place)
        rw [hcap] at h
        exact h rfl rfl
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg hc2]
    all_goals
      rw [hlu, bind_ok]
      have hpb_iff : Fl4SpecA64.ptBitsLeft (lvA l) = (psA sz).val ↔ lu.shift = psA sz := by
        rw [ptBitsLeft_lvA hl3, ← hsh]
        exact ⟨fun e => UScalar.eq_of_val_eq e, fun e => by rw [e]⟩
      by_cases hls : lu.shift = psA sz
      swap
      · simp only [show (lu.shift != psA sz) = true by simpa using hls, ↓reduceIte]
        rw [if_pos (fun e => hls (hpb_iff.1 e))]
        exact Or.inl ⟨_, _, rfl, rfl, Or.inl ⟨rfl, show Fl4SpecA64.ptBitsLeft (lvA l) = lu.shift.val by rw [ptBitsLeft_lvA hl3, hsh]⟩⟩
      simp only [hls, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (not_not.2 (hpb_iff.2 hls))]
      rw [rights_readableA, bind_ok,
        show layout.paddr fp = ok (core.num.U64.wrapping_sub fp layout.PPTR_BASE) from rfl, bind_ok]
      obtain ⟨e, hme, he⟩ := spec_ex_fd (mup_specA (core.num.U64.wrapping_sub fp layout.PPTR_BASE) vm a2 (psA sz)
        (decide (Fl4SpecA64.Rights.allowRead ∈ vmRightsOfA rt)))
      rw [hme, bind_ok]
      -- the restart and the cap write
      have hEnc : CapRt.EncWf (.Frame fp sz rt dev true false asid1 a0) := by
        simp only [CapRt.EncWf]; exact ⟨hcanP, by omega, by omega, hcan⟩
      have hca : CapRelA (.Frame fp sz rt dev true false asid1 a0) (.archObjectCap (.frameCap (specPtr fp)
          (vmRightsOfA rt) (frameSizeOfA sz) dev (some (asidOfA asid1, a0.bv)))) :=
        ⟨⟨hr1, hr3, ⟨hwf, by simp, fun _ => hasid1, by simp⟩, hov⟩, rfl⟩
      obtain ⟨x, s2, σ2, hkx, hst, hset, hsc, hσ2, HS, hksb2, R2, hcpu2, -, hJ2, hFr2⟩ :=
        restart_setcapJA E RS cte hab hos hEnc hca
      rw [hst, bind_ok, hsc, bind_ok]
      -- the descriptor
      obtain ⟨hKal, hS1A, -⟩ := E.vsLeafA
      obtain ⟨tq, hkq, htq, -⟩ := R.pt p hp
      have hidx := idxA_lt a0 lu.shift
      have hlvp : Z.Lv p = 3 - l := by omega
      have hl2 : l ≤ 2 := by
        have := congrArg UScalar.val hls; rw [hsh] at this; omega
      have hk1 : 0 < Z.Lv p := by omega
      have hpg : decide (psA sz = 12#u64) = decide (Z.Lv p = 3) := by
        have e12 : (12#u64 : U64).val = 12 := rfl
        apply decide_eq_decide.2
        constructor
        · intro e; have := congrArg UScalar.val (hls.trans e); rw [hsh, e12] at this; omega
        · intro e; apply UScalar.eq_of_val_eq; rw [← hls, hsh, e12]; omega
      have hsm : decide (frameSizeOfA sz = .armSmallPage) = decide (Z.Lv p = 3) := by
        rw [← hpg]; cases sz <;> decide
      have hshA : shiftA (Z.Lv p) = (psA sz).val := by
        unfold shiftA; have := congrArg UScalar.val hls; rw [hsh] at this; omega
      rw [hpg] at he
      have hwr : PteRelA Z.S1 Z.Lv (Z.Lv p) e (Fl4SpecA64.makeUserPte
          (Fl4SpecA64.addrFromPPtr (specPtr fp)) (Fl4SpecA64.attribsFromWord a2.bv)
          (Fl4SpecA64.maskVmRights (vmRightsOfA rt) (Fl4SpecA64.dataToRights a1.bv)) (vmRightsOfA rt)
          (frameSizeOfA sz)) := by
        unfold Fl4SpecA64.makeUserPte
        rw [addr_specA, hsm, ← rightsW_specA, ← hvmr]
        exact pteRel_mupA hk1 (R.lv p hp) rfl he (by rw [hshA]; exact FP.al) FP.pa
      have hA : ¬ AsW (L.ksb s2) (peAF p (idxA a0 lu.shift)) := by rw [hksb2]; exact hS1A p hp _ hidx
      have hK2 : Aligned (L.ksb s2) := by rw [hksb2]; exact hKal
      obtain ⟨-, σ3, hstore, R4, -⟩ := write_storePteA R2 hp hidx hwr hA hK2
        (fun _ h => by unfold Fl4SpecA64.makeUserPte at h; cases h)
      obtain ⟨t', hσ3, happ⟩ := storePte_eq2A R2 hp hidx hstore
      -- `install_page`
      have hsla : Aligned lu.slot := by rw [hsl]; exact peAF_alignedA (R.al_mod hp) hidx
      obtain ⟨s', hks', hcpu', hm', hfl⟩ := install_pageA (L := L) ar s2 a lu e r0 asid1 a0 a2 hsla
      -- the spec's perform
      have hkq1 : (stUpdA σ σ.curThread x .restart).kheap (specPtr p) = some (.archObj (.pageTable tq)) :=
        stUpd_keep hkx hkq (fun _ h => by cases h)
      have hlt : Fl4SpecA64.levelType (lvA l) = ptTyA (Z.Lv p) := by rw [levelType_lvA hl3, hlvp]
      have hpte := ptesOf_atA hkq1 (ptT := Fl4SpecA64.levelType (lvA l)) (by rw [htq, hlt]) (R.al_mod hp) hidx
      rw [← hsl] at hpte
      rw [← hsl] at hstore
      rw [← hlt] at hstore
      obtain ⟨σ', hσ', hms⟩ := perfPgMap_memA (cap := .frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (some (asidOfA asid1, a0.bv))) rfl (getPte_runA hpte) hσ2 hstore
      refine Or.inr ⟨s', (hfl _).bind (fun _ => rfl), _, rfl, _, hset, σ', hσ', ?_⟩
      have R5 : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s') (L.ksb (L.wr s2 lu.slot e)) σ3 := by
        rw [hsl]
        refine R4.of_mem fun b hb => ?_
        rw [← hsl]
        exact hm' b (R4.foot_alignedA (by rw [L.ksb_wr]; exact hK2) b hb)
      have VR : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s') (L.ksb s') σ' := by
        rw [hks', ← L.ksb_wr s2 lu.slot e]
        exact R5.of_msA hms
      refine ⟨VR, asid1, a0, fun a' har hT hnul hTO _ => ?_⟩
      rw [hcap]
      obtain ⟨J2, hT2⟩ := hJ2 hT hnul (by simp) (by rw [← capAtA_eq, hcap]; simp)
        (UA.of_shapeA (by rw [← capAtA_eq, hcap] <;> rfl) fun h => by rw [← capAtA_eq, hcap] at h; simp [isUtA] at h)
        ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ => hva⟩
        (PtSrcA.nopt fun _ _ _ _ h => by cases h)
      subst hσ3
      exact (map_finJA_leaf E J2 hT2 hksb2 hcpu2 hp (hTO p hp) hidx hks' hcpu'
        (fun w hw hne => by rw [hm' w hw, hsl, mem_wr_ne' (peAF_alignedA (R.al_mod hp) hidx) hw (Ne.symm hne)])
        hms VR (fun ppn h => by rw [happ] at h; unfold Fl4SpecA64.makeUserPte at h; cases h) hFr2 hos).imp_left
        fun J => J.of_arA har
  | _ =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, vspace.check_vspace, error.invalid_cap,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok, ite_self]
    exact Or.inl ⟨_, _, rfl, nonroot _ hvc' (by simp) (by simp) (by simp), errNR⟩

/-- **Stage-1 `ARMPageMap` refines l4v** (module docstring; x86 `frame_map_rel`): `page_map_refinesGA`'s post
without the lift's obligation. -/
theorem page_map_refinesA (ar : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {sp : U64}
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra sp) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    {fp asid0 va0 rt : U64} {sz : capability.FrameSize} {dev mp : Bool}
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp false asid0 va0)
    (FP : FrPlA sz fp mp asid0)
    (slbl : Fl4SpecA64.Data) (hl : Fl4SpecA64.invocationType slbl = .archInvocationLabel .armPageMap)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x) (call : Bool)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid) :
    PgMapRelA (L := L) ar Z σ ((Fl4SpecA64.decodeFrameInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid0 va0)) exs).run σ) s a
      (vspace.decode_frame st ar s a fl4_abi.label.ARMPageMap length (cslotAddrA cte)
        (.Frame fp sz rt dev mp false asid0 va0) call buf extra) :=
  (page_map_refinesGA ar E ⟨⟨_, _, _, _, P⟩, Y, hrun, hcur, hvs, hvc, hsub⟩ cte hab hos hcap FP slbl hl
    length buf args hlen hargs call x0 hx0 exs hex hS1 hHi).weakA

end top

end

end Fl4ProofsA64.P3
