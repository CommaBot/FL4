/-
P3 (aarch64, A64-P3 Stage 5, line witvs): **the four VS arms' premises, jointly, per arm** (`VsScopeA.ptMapHi`,
`ptMapS2`, `frameMapS2`, `ptUnmapT2`), at the state `w1vR` (`P3/A64WitVsPremA`) and the model arch `AR1`:
**`wit_ptMapHi_prems`**, **`wit_ptMapS2_prems`**, **`wit_frameMapS2_prems`**, **`wit_ptUnmapT2_prems`**. The arch
premises `ArchKeepsA` / `S2IpaE` are `wit_archKeeps` / `wit_s2Ipa` (`P3/A64WitVsArchA`).

This is a **premise-level** witness. **Not shown:**
* **the whole record (`JStage3A` / `JSyscallA`) is not proved satisfiable with non-empty Stage-2 roots, high
  windows or Stage-2 tables**;
* hence the record-dependent premises: `TabOffA` / `ExtTabOffA` (`hTO`, `hEO`), `DecPre` (`d`), `DecPinA`
  (`hpin`) and the success of the spec decode;
* `ptUnmapT2`'s [J] premise `hUniq`.

Hypotheses: `BootLayA`, `BootKsA`, `BootLay1` (inhabited by `layA`, `layK`, `lay1`); [P] `OpaqueWA` (`ipaBits`).
New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitVsPremA
import Fl4ProofsA64.P3.A64WitVsExtA
import Fl4ProofsA64.P3.A64WitVsArchA
import Fl4ProofsA64.P3.Stage3ArmPtMapS2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

noncomputable section
open Classical

section arms
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}
variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)
include hL hK P

local notation "SR" v0 "," v1 "," v2 => w1vR kb ib nc r now mt sl uw v0 v1 v2

/-- The invoked slot as the spec names it: a slot of the root CNode. -/
theorem cteV {j : Nat} (hj : j < 8192) :
    AbsSlotA (w1vThA kb ib nc) (w1RrSlotA j) ∧ cslotAddrA (w1RrSlotA j) = rsV j ∧
      ∃ pc, (w1RrSlotA j).1 = specPtr pc ∧ w1vThA kb ib nc pc = some (.cnode (w1RrSlotA j).2.length) := by
  have h : w1vThA kb ib nc (bwv RRn) = some (.cnode (w1RrSlotA j).2.length) := by
    rw [show (w1RrSlotA j).2.length = 13 from length_bitsOfA j 13]
    exact w1vTh_old hL hK P w1ThA_rr
  exact ⟨⟨bwv RRn, rfl, Or.inl h⟩, cslotAddr_rrA hL hK P hj, bwv RRn, rfl, h⟩

/-- The extra slot `x0` of an arm: `vspace::extra` reads it. -/
theorem extraR (s : BS) {j : Nat} (hj : j < 8192) :
    vspace.extra (extraV (rsV j)) 0#usize = ok (some (rsV j)) := by
  have ne : rsV j ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e; rw [rsV_val hj] at this; simp at this
  have ix : Aeneas.Std.Array.index_usize (extraV (rsV j)) 0#usize = ok (rsV j) := by
    rfl
  unfold vspace.extra
  rw [if_neg (by decide), ix, bind_ok]
  simp [obj.Slot.is_null, ne]

/-- A `w1` page-table cap names one of `w1`'s three tables, so never the new Stage-2 table. -/
theorem capOf_ne_t2 (i : Nat) (mp : Bool) (a v : U64) : capOf nc i ≠ .PageTable (bwv T2n) mp a v := by
  have no : ∀ t : Nat, t = L1b ∨ t = L2b ∨ t = L3b → bwv t ≠ bwv T2n := fun t ht e => by
    have := congrArg UScalar.val e
    rw [vT2, bwv_val (by rcases ht with rfl | rfl | rfl <;> norm_num)] at this
    omega
  intro h
  unfold capOf at h
  by_cases h1 : i < 16
  · rw [slotC_lo h1] at h
    interval_cases i <;> cases h
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2] at h
    cases h
  rw [slotC_hi (by omega)] at h
  generalize i - (16 + nc) = k at h
  by_cases h3 : k < 37
  · interval_cases k
    all_goals first
      | exact no L1b (Or.inl rfl) (capability.Cap.PageTable.inj h).1
      | exact no L2b (Or.inr (Or.inl rfl)) (capability.Cap.PageTable.inj h).1
      | exact no L3b (Or.inr (Or.inr rfl)) (capability.Cap.PageTable.inj h).1
      | cases h
  · rw [tailC_big (by omega)] at h
    cases h

/-- **`hno`**: no other slot of `OS` holds a cap to the mapped Stage-2 table. -/
theorem hnoR (v0 v1 v2 : U64) : ∀ y ∈ w1OS kb ib nc, y ≠ rsV (53 + nc + 2) → ∀ (mp : Bool) (a0 v0' : U64),
    capA bst (SR v0, v1, v2) y ≠ .PageTable (bwv T2n) mp a0 v0' := by
  intro y hy hne mp a0 v0' h
  have h128 := P.w0.nc128
  rw [capR_keep P hy] at h
  rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with e | ⟨k, hk, hx, e, -⟩
  · rw [e] at h
    rcases w1OS_val P hy with ⟨t, c, i, hT, hc, et, hi, ex, -⟩ | ⟨i, hi, ex, -⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, ex, -⟩
    · have : y ∈ bootOS kb ib nc := Or.inl ⟨t, hT, i, hi, ex⟩
      rw [cap_idle P this] at h
      cases h
    · rw [ex, cap_rt P hi] at h
      split_ifs at h <;> cases h
    · rw [cap_root P hi ex] at h
      exact capOf_ne_t2 hL hK P i mp a0 v0' h
    · have : y ∈ bootOS kb ib nc := Or.inr ⟨j, hj, ex⟩
      rw [cap_idle P this] at h
      cases h
  · rw [e] at h
    have k2 : k ≠ 2 := fun k2 => hne (UScalar.eq_of_val_eq (by rw [rsV_val (by omega), hx, k2]; omega))
    interval_cases k
    · cases h
    · cases h
    · exact k2 rfl
    · have := (capability.Cap.PageTable.inj h).1
      have := congrArg UScalar.val this
      rw [vUP, vT2] at this
      omega
    · cases h

omit hL hK in
theorem upNotS2 : (bwv UPn) ∉ S2PgE w1vX w1vT2 ∧ (bwv UPn) ∉ w1vY := by
  have no : ∀ t : U64, t.val ≠ UPn → bwv UPn ≠ t := fun t h e => h (by rw [← e, vUP])
  refine ⟨?_, fun h => no _ (by rw [vHW]; omega) h⟩
  rintro (h | ⟨q, hq, h | h⟩)
  · exact no _ (by rw [vT2]; omega) h
  · obtain rfl : q = bwv S2n := hq
    exact no _ (by rw [vS2]; omega) h
  · obtain rfl : q = bwv S2n := hq
    exact no _ (by rw [waWin_valA (by rw [vS2]; norm_num), vS2]; omega) h

/-- **`ptMapHi`**: its state premises and FL4's run, jointly. -/
theorem wit_ptMapHi_prems (v1 v2 : U64) :
    let s := (SR 18446743936270598144#u64, v1, v2)
    let slot := rsV (53 + nc + 3)
    let x0 := rsV (53 + nc + 1)
    bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM ∧
    (AbsSlotA (w1vThA kb ib nc) (w1RrSlotA (53 + nc + 3)) ∧ cslotAddrA (w1RrSlotA (53 + nc + 3)) = slot) ∧
    capAtA (bL.mem s) slot = .PageTable (bwv UPn) false 0#u64 0#u64 ∧
    UnmPtA w1Tb w1vY (w1OS kb ib nc) (w1H kb ib nc).tcbs (bL.mem s) (w1vSA kb ib nc now mt sl) (bwv UPn) ∧
    (bwv UPn) ∉ S2PgE w1vX w1vT2 ∧ (bwv UPn) ∉ w1vY ∧
    vspace.extra (extraV x0) 0#usize = ok (some x0) ∧
    capA bst s x0 = .HighVSpace (bwv HWn) true 3#u64 ∧
    msg.syscall_arg bst s (bL.curW s) 0#u64 0#u64 = ok 18446743936270598144#u64 ∧
    (slot ∈ w1OS kb ib nc ∧ SlotCov bst (w1OS kb ib nc) s slot ∧ x0 ∈ w1OS kb ib nc ∧
      SlotCov bst (w1OS kb ib nc) s x0) ∧
    ∃ s3, vspace.map_high_page_table bst s slot (bwv UPn) (.HighVSpace (bwv HWn) true 3#u64)
      18446743936270598144#u64 = ok (core.result.Result.Ok (), s3) := by
  intro s slot x0
  have h128 := P.w0.nc128
  have c := cteV hL hK P (j := 53 + nc + 3) (by omega)
  refine ⟨hnvmR P, ⟨c.1, c.2.1⟩, capR_new P (k := 3) (by omega), unmPtR P, (upNotS2 P).1, (upNotS2 P).2,
    extraR hL hK P s (by omega), capR_new P (k := 1) (by omega), ?_,
    ⟨rsV_os (by omega), slotCovR P (by omega), rsV_os (by omega), slotCovR P (by omega)⟩, ptMapHiR P⟩
  rw [curR P]
  exact (argsR P 0#u64).1

/-- **`ptMapS2`**: its state premises, the root lookup and FL4's run, jointly. -/
theorem wit_ptMapS2_prems (O : OpaqueWA) (a : WA) (v1 v2 : U64) :
    let s := (SR 1073741824#u64, v1, v2)
    let slot := rsV (53 + nc + 3)
    let x0 := rsV (53 + nc + 0)
    bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM ∧
    S2IpaE AR1 a ∧ Fl4SpecA64.s2IpaLimit.toNat < 2 ^ 47 ∧
    (AbsSlotA (w1vThA kb ib nc) (w1RrSlotA (53 + nc + 3)) ∧ cslotAddrA (w1RrSlotA (53 + nc + 3)) = slot) ∧
    capAtA (bL.mem s) slot = .PageTable (bwv UPn) false 0#u64 0#u64 ∧
    UnmPtA w1Tb w1vY (w1OS kb ib nc) (w1H kb ib nc).tcbs (bL.mem s) (w1vSA kb ib nc now mt sl) (bwv UPn) ∧
    (bwv UPn) ∉ S2PgE w1vX w1vT2 ∧ (bwv UPn) ∉ w1vY ∧
    vspace.extra (extraV x0) 0#usize = ok (some x0) ∧
    capA bst s x0 = .Ept (bwv S2n) 0#u64 true 2#u64 0#u64 ∧
    ept.root bst s (.Ept (bwv S2n) 0#u64 true 2#u64 0#u64) 1#u64 = ok (core.result.Result.Ok (bwv S2n, 2#u64)) ∧
    msg.syscall_arg bst s (bL.curW s) 0#u64 0#u64 = ok 1073741824#u64 ∧
    (slot ∈ w1OS kb ib nc ∧ SlotCov bst (w1OS kb ib nc) s slot ∧ x0 ∈ w1OS kb ib nc ∧
      SlotCov bst (w1OS kb ib nc) s x0) ∧
    ∃ s3 a3, ept.map_table bst AR1 s a (bwv S2n) 2#u64 1073741824#u64 (bwv UPn) slot =
      ok (core.result.Result.Ok (), s3, a3) := by
  intro s slot x0
  have h128 := P.w0.nc128
  have c := cteV hL hK P (j := 53 + nc + 3) (by omega)
  have lim : Fl4SpecA64.s2IpaLimit.toNat < 2 ^ 47 := by
    unfold Fl4SpecA64.s2IpaLimit
    rw [O.ipaBits]
    decide
  refine ⟨hnvmR P, wit_s2Ipa O a, lim, ⟨c.1, c.2.1⟩, capR_new P (k := 3) (by omega), unmPtR P, (upNotS2 P).1,
    (upNotS2 P).2, extraR hL hK P s (by omega), capR_new P (k := 0) (by omega), eptRootR P, ?_,
    ⟨rsV_os (by omega), slotCovR P (by omega), rsV_os (by omega), slotCovR P (by omega)⟩,
    ptMapS2R P AR1 a Fl4ProofsA64.P3.Wit2.ar1_total rfl⟩
  rw [curR P]
  exact (argsR P 0#u64).1

/-- **`frameMapS2`**: its state and message premises, the root lookup and FL4's run, jointly. -/
theorem wit_frameMapS2_prems (O : OpaqueWA) (a : WA) (attr : U64) :
    let s := (SR 2097152#u64, 3#u64, attr)
    let slot := rsV (53 + nc + 4)
    let x0 := rsV (53 + nc + 0)
    bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM ∧
    S2IpaE AR1 a ∧
    (AbsSlotA (w1vThA kb ib nc) (w1RrSlotA (53 + nc + 4)) ∧ cslotAddrA (w1RrSlotA (53 + nc + 4)) = slot ∧
      ∃ pc, (w1RrSlotA (53 + nc + 4)).1 = specPtr pc ∧
        w1vThA kb ib nc pc = some (.cnode (w1RrSlotA (53 + nc + 4)).2.length)) ∧
    capAtA (bL.mem s) slot = .Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64 ∧
    FrPlA .Large (bwv FRn) false 0#u64 ∧
    vspace.extra (extraV x0) 0#usize = ok (some x0) ∧
    capA bst s x0 = .Ept (bwv S2n) 0#u64 true 2#u64 0#u64 ∧
    ept.root bst s (.Ept (bwv S2n) 0#u64 true 2#u64 0#u64) 1#u64 = ok (core.result.Result.Ok (bwv S2n, 2#u64)) ∧
    (msg.syscall_arg bst s (bL.curW s) 0#u64 0#u64 = ok 2097152#u64 ∧
      msg.syscall_arg bst s (bL.curW s) 0#u64 1#u64 = ok 3#u64 ∧
      msg.syscall_arg bst s (bL.curW s) 0#u64 2#u64 = ok attr) ∧
    (∃ rr, capability.Rights.from_word 3#u64 = ok rr ∧ capability.mask_vm_rights 3#u64 rr = ok 3#u64) ∧
    (3#u64 : U64) = capability.VM_READ_WRITE ∧
    vmRightsOfA 3#u64 = Fl4SpecA64.maskVmRights (vmRightsOfA 3#u64) (Fl4SpecA64.dataToRights (3#u64 : U64).bv) ∧
    (slot ∈ w1OS kb ib nc ∧ SlotCov bst (w1OS kb ib nc) s slot ∧ x0 ∈ w1OS kb ib nc ∧
      SlotCov bst (w1OS kb ib nc) s x0) ∧
    ∃ s3 a3, ept.map_frame bst AR1 s a (bwv S2n) 2#u64 2097152#u64 3#u64 attr (bwv FRn) .Large 3#u64 false 0#u64
      0#u64 slot = ok (core.result.Result.Ok (), s3, a3) := by
  intro s slot x0
  have h128 := P.w0.nc128
  have c := cteV hL hK P (j := 53 + nc + 4) (by omega)
  have fp : FrPlA .Large (bwv FRn) false 0#u64 := by
    have e : (core.num.U64.wrapping_sub (bwv FRn) layout.PPTR_BASE).val = FRn - 18446603336221196288 := by
      have b : (layout.PPTR_BASE : U64) = 18446603336221196288#u64 := by simp [layout.PPTR_BASE]
      rw [b]; rfl
    refine ⟨?_, by rw [e]; norm_num, by simp⟩
    rw [e, show (psA .Large).val = 21 from rfl]
    norm_num
  have mask : ∃ rr, capability.Rights.from_word 3#u64 = ok rr ∧ capability.mask_vm_rights 3#u64 rr = ok 3#u64 := by
    refine ⟨⟨true, true, false, false⟩, ?_, ?_⟩
    · unfold capability.Rights.from_word
      simp only [lift, bind_ok]
      rfl
    simp [capability.mask_vm_rights, capability.VM_READ_ONLY, capability.VM_READ_WRITE]
  have spec : vmRightsOfA 3#u64 =
      Fl4SpecA64.maskVmRights (vmRightsOfA 3#u64) (Fl4SpecA64.dataToRights (3#u64 : U64).bv) := by
    have rw3 : vmRightsOfA 3#u64 = Fl4SpecA64.vmReadWrite := by
      unfold vmRightsOfA; rw [if_pos (by simp)]
    rw [rw3]
    unfold Fl4SpecA64.maskVmRights Fl4SpecA64.validateVmRights
    have hr : Fl4SpecA64.Rights.allowRead ∈ Fl4SpecA64.vmReadWrite ∩ Fl4SpecA64.dataToRights (3#u64 : U64).bv :=
      ⟨by simp [Fl4SpecA64.vmReadWrite], show _ = true by decide⟩
    have hw : Fl4SpecA64.Rights.allowWrite ∈ Fl4SpecA64.vmReadWrite ∩ Fl4SpecA64.dataToRights (3#u64 : U64).bv :=
      ⟨by simp [Fl4SpecA64.vmReadWrite], show _ = true by decide⟩
    rw [if_pos hr, if_pos hw]
  have args := argsR (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (v0 := 2097152#u64) (v1 := 3#u64)
    (v2 := attr) P 0#u64
  refine ⟨hnvmR P, wit_s2Ipa O a, c, capR_new P (k := 4) (by omega), fp, extraR hL hK P s (by omega),
    capR_new P (k := 0) (by omega), eptRootR P, ?_, mask, by simp [capability.VM_READ_WRITE], spec,
    ⟨rsV_os (by omega), slotCovR P (by omega), rsV_os (by omega), slotCovR P (by omega)⟩,
    frameMapS2R P AR1 a Fl4ProofsA64.P3.Wit2.ar1_total rfl attr⟩
  rw [curR P]
  exact args

/-- **`ptUnmapT2`**: its state premises, the finality run, the spec root kind and `hno`, jointly (`hUniq` [J] is not
shown). -/
theorem wit_ptUnmapT2_prems (O : OpaqueWA) (a : WA) (v0 v1 v2 : U64) :
    let s := (SR v0, v1, v2)
    let slot := rsV (53 + nc + 2)
    bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM ∧
    S2IpaE AR1 a ∧
    (AbsSlotA (w1vThA kb ib nc) (w1RrSlotA (53 + nc + 2)) ∧ cslotAddrA (w1RrSlotA (53 + nc + 2)) = slot) ∧
    (bwv T2n) ∈ w1vT2 ∧
    capA bst s slot = .PageTable (bwv T2n) true 2#u64 0#u64 ∧
    cdt.is_final_capability bst s slot = ok true ∧
    (Fl4SpecA64.asidRootKind (w1vSA kb ib nc now mt sl) (BitVec.ofNat 16 (2#u64 : U64).val) =
        some Fl4SpecA64.ExtRootKind.stage2 ∧ Fl4SpecA64.ExtRootKind.stage2 ≠ .stage1) ∧
    (∀ y ∈ w1OS kb ib nc, y ≠ slot → ∀ (mp : Bool) (a0 v0' : U64), capA bst s y ≠ .PageTable (bwv T2n) mp a0 v0') ∧
    (slot ∈ w1OS kb ib nc ∧ SlotCov bst (w1OS kb ib nc) s slot) := by
  intro s slot
  have h128 := P.w0.nc128
  have c := cteV hL hK P (j := 53 + nc + 2) (by omega)
  have kind : Fl4SpecA64.asidRootKind (w1vSA kb ib nc now mt sl) (BitVec.ofNat 16 (2#u64 : U64).val) =
      some Fl4SpecA64.ExtRootKind.stage2 := by
    have two : BitVec.ofNat 16 (2#u64 : U64).val = (2 : BitVec 16) := rfl
    have pool : w1vPoolA (Fl4SpecA64.asidLowBitsOf 2) = some (.asidPoolVSpace (specPtr (bwv S2n))) := by
      unfold w1vPoolA; rw [if_pos (by decide)]
    have tab : (w1vSA kb ib nc now mt sl).archState.armAsidTable (Fl4SpecA64.asidHighBitsOf 2) =
        some (specPtr (bwv PLb)) := by
      show w1AsidA (Fl4SpecA64.asidHighBitsOf 2) = _
      unfold w1AsidA; rw [if_pos (by decide)]
    have v : Fl4SpecA64.vspaceForAsid 2 (w1vSA kb ib nc now mt sl) = some (specPtr (bwv S2n)) := by
      rw [vspaceForAsid_posA (by decide), specVsA_eqA tab w1vK_pl, pool]
      rfl
    have k : (w1vSA kb ib nc now mt sl).kheap (specPtr (bwv S2n)) =
        some (.archObj (.ext (.stage2Root w1vEsA))) := w1vK_s2
    rw [two]
    unfold Fl4SpecA64.asidRootKind
    rw [v]
    unfold Option.map Fl4SpecA64.rootKindAt Fl4SpecA64.extObjAt
    simp only [k]
  exact ⟨hnvmR P, wit_s2Ipa O a, ⟨c.1, c.2.1⟩, rfl, capR_new P (k := 2) (by omega), finalT2R P v0,
    ⟨kind, fun e => by cases e⟩, hnoR hL hK P v0 v1 v2, rsV_os (by omega), slotCovR P (by omega)⟩

end arms

end

end Fl4ProofsA64.P3.Wit
