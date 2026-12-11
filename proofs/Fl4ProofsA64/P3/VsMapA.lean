/-
P3 (aarch64, A64-P3 S3 gen 19, ruling 19:10Z item 2): **Stage-1 `ARMPageTableMap`** — FL4's `vspace::decode_page_table`
(`vspace.rs` 1091–1144) at label `ARMPageTableMap` on a plain `Cap::PageTable` with a Stage-1 root (`Cap::Pml4`) in the
first extra slot, against l4v's `decode_page_table_invocation` (`decode_pt_inv_map`, `ArchDecode_A`) followed by
`set_thread_state Restart` and `perform_page_table_invocation` (`perform_pt_inv_map`, `Arch_A`), as
`handle_invocation` runs them. The A64 twin of x86's `P3/VsPtMap` / `P3/VsPtMapRel` (`pt_map_rel`).

* **The words** (`make_user_table`, `vspace.rs` 199): A64 P1's `s1tab_v` (QueueS1Map: `e & 3 = 3`, `e & ADDR_MASK =
  paddr`), `ppn_specA` (l4v's `ppn_from_pptr` of the shifted pointer is the address bits' page number),
  **`pteRel_mutA`** (the descriptor is `PteRelA`-related to l4v's `PageTablePTE (ppn_from_pptr p)` one level up);
  `top_iffA` (l4v's `user_vtop < vaddr`, with the generation-7 `userVtop` hook, is FL4's `vaddr > USER_TOP`),
  `ws1A` / `mask_lvA` (FL4's `vaddr & !(2^shift - 1)` is l4v's `vaddr && ~~ mask (pt_bits_left level)`),
  `canon_ltA` (the new cap's address encodes), `valid_bitA` / `pteRel_invA` (FL4's `D_VALID` test is l4v's
  `old_pte ≠ InvalidPTE`).
* **The new table joins the Stage-1 tables** (pure): `PteRelA.monoA` (`PteRelA` reads `Lv` only at a related
  table), **`VsRelA.addPtA`**: a page table `ptr ∉ Tb` whose FL4 words are invalid and whose spec object is a
  `NormalPT_T` table of `InvalidPTE`s joins `Tb` at any depth `n ∈ 1..3` (`Lv` updated at `ptr` only); with
  `write_storePteA` this is A64 P1's `VsTy.map_table` on the P3 relation.
* **The lookups**: `find_asid_raw_errA` / **`find_asid_tbA`** (`find_asid`'s errors are `InvalidRoot`; its root is a
  Stage-1 root of `Tb` at depth 0), `findVs_errA` (l4v's hooked `find_vspace_for_asid` answers `InvalidRoot` when
  the ASID names no root or an FL4 root), **`check_vspaceA`** (FL4's `check_vspace` of a mapped `Pml4` cap against
  l4v's `find_vspace_for_asid` and the root compare: `ChkRelA`).
* **The spec side**: `ptTailA` / `ptRestA` (l4v's `decode_pt_inv_map` after `check_vspace_root` and the `user_vtop`
  check, and after the root compare), `ptDec_truncA`, `ptDec_mappedA`, `ptDec_noRootA`, `ptDec_topA`, `ptDec_bodyA`,
  **`ptRest_runA`**, `ptInv_mapA` (the label dispatch of `decode_page_table_invocation`).
* **`pt_map_refinesA`** (x86 `pt_map_rel`): under `JEntA`, FL4's decode either fails with an error related to the
  spec decode's (`VsErrRelA`: `SysErrRelA` or `InvalidCapability`), nothing changed, or succeeds, the spec decodes
  the map deterministically, and `set_thread_state cur Restart` followed by `perform_page_table_invocation` has an
  outcome whose `VsRelA` holds against FL4's state **at the ghosts `insert ptr S1` and `Lv` updated at `ptr`**
  (`PtMapPostA`; the restart by `JEntA.restartA`, the cap write by `StateRelA.setAbsA` and A64 P1's `set_cap_eq`,
  the descriptor by `VsRelA.addPtA` and `write_storePteA`, the cache clean by `doMachineOp_okA`). (Gen 22) It is
  the corollary of **`pt_map_refinesGA`**, whose post `PtMapPostGA` adds the lift's obligation `MapJA` (`P3/VsTabJA`:
  the restart and cap write by `restart_setcapJA`, the descriptor write by `map_finJA`), read by `pt_map_jA`
  (`P3/VsMapJA`); its restart-site hypotheses are bundled as `RsSiteA`.

**Decode-site hypotheses** (not named premises; listed for the premise accounting as `RegViewA` / `BufViewA`):
* **`UnmPtA`** [J-side, decode-site] — *an unmapped page table is all-invalid and unreferenced* (ruling 19:10Z item
  2): `ptr` is no Stage-1 table of the relation (so no related descriptor names it: a `PteRelA` table descriptor names
  a table of `Tb`), page-aligned, no window's level-1 table, its physical address below 2^44 (PORTING.md's **[P]**),
  its 512 FL4 words invalid and in no `OS` slot and no TCB, and the spec's object at `specPtr ptr` a `NormalPT_T`
  page table of `InvalidPTE`s. Discharged later by A64-S1A's B3 (A64 P1's `UnmT` / `S1Pl` and the object creation).
* **`hS1` / `hHi`** — the extra cap is no `Ept` and no `HighVSpace` cap (ruling: strictly Stage-1 roots; FL4's other
  two branches, `ept::map_table` and `map_high_page_table`, are `performExtVSpace` work).
* The restart's case hypotheses (`P`, `Y`, `hrun`, `hcur`, `hvs`, `hvc`, as `JEntA.restartA`), the slot's place
  (`hos`, `hsub`, `hab`), the message (`hlen`, `hargs`: `argsJ`) and the extra cap (`ExtraRelA`: `ExtraOKA.rel1`).

**Changed statement (gen 30, forced by ruling 01:13Z item 1):** `PtMapPostGA` takes the invoked slot `sl` and adds
`1 ≤ n` and `∃ asid va` with `MapJA … sl (.PageTable ptr true asid va)` (the slot frame); `pt_map_refinesGA`'s post
at `sl := cslotAddrA cte`. `pt_map_refinesA` unchanged.

No named premise.
-/
import Fl4ProofsA64.P3.VsTabJA
import Fl4ProofsA64.P3.VsUnmapA
import Fl4ProofsA64.P3.VsPtMapVsuA
import Fl4ProofsA64.P1.QueueS1Map
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Words -/

theorem ws_valA (ptr : U64) :
    (core.num.U64.wrapping_sub ptr layout.PPTR_BASE).val = (ptr.val + 140737488355328) % 2 ^ 64 := by
  rw [pptrBase_litA]
  simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]

/-- l4v's `ppn_from_pptr` of FL4's shifted pointer: the page number of `paddr(ptr)`. -/
theorem ppn_specA (ptr : U64) :
    Fl4SpecA64.ppnFromPptr (specPtr ptr) =
      BitVec.ofNat 32 ((core.num.U64.wrapping_sub ptr layout.PPTR_BASE).val / 4096) := by
  unfold Fl4SpecA64.ppnFromPptr
  rw [addrFromPPtr_specPtr]
  apply BitVec.eq_of_toNat_eq
  have e1 : (ptr.bv - fl4PptrBaseA).toNat = (ptr.val + 140737488355328) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]
    show (2 ^ 64 - 18446603336221196288 + ptr.bv.toNat) % 2 ^ 64 = _
    have : ptr.bv.toNat = ptr.val := rfl
    omega
  show (BitVec.setWidth Fl4SpecA64.ppnLen ((ptr.bv - fl4PptrBaseA) >>> Fl4SpecA64.pageBits)).toNat =
    (BitVec.ofNat 32 ((core.num.U64.wrapping_sub ptr layout.PPTR_BASE).val / 4096)).toNat
  have hipa : Fl4SpecA64.ipaSize = 44 := rfl
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, e1, Nat.shiftRight_eq_div_pow,
    ws_valA, Fl4SpecA64.ppnLen, Fl4SpecA64.pageBits, hipa, Nat.reducePow]

/-- **`make_user_table`'s descriptor against l4v's `PageTablePTE`** (module docstring): a table descriptor (`e & 3 =
3`) whose address bits are `paddr(ptr)` (below 2^44) names `ptr`, a table of `Tb` one level below. -/
theorem pteRel_mutA {Tb : Set U64} {Lv : U64 → Nat} {k : Nat} {ptr v : U64} (hk : k < 3)
    (hv3 : (v &&& 3#u64) = 3#u64) (hvm : (v &&& vspace.ADDR_MASK) = core.num.U64.wrapping_sub ptr layout.PPTR_BASE)
    (hpa : (core.num.U64.wrapping_sub ptr layout.PPTR_BASE).val < 2 ^ 44) (hT : ptr ∈ Tb) (hL : Lv ptr = k + 1) :
    PteRelA Tb Lv k v (.pageTablePTE (Fl4SpecA64.ppnFromPptr (specPtr ptr))) := by
  have hd : dAddrA v = core.num.U64.wrapping_sub ptr layout.PPTR_BASE := by
    rw [← hvm]; unfold vspace.ADDR_MASK dAddrA; rfl
  obtain ⟨h0, h1⟩ := (and3_bitsA v).1 hv3
  have ht : dTabA v = ptr := by unfold dTabA; rw [hd, ← pptrBase_litA]; exact wa_ws ptr layout.PPTR_BASE
  refine ⟨hk, h0, h1, by rw [hd]; exact hpa, ?_, by rw [ht]; exact hT, by rw [ht]; exact hL⟩
  unfold ppnA
  rw [ppn_specA, hd]

/-- l4v's `user_vtop < vaddr` (the generation-7 `userVtop` hook) is FL4's `vaddr > USER_TOP`. -/
theorem top_iffA (v : U64) : Fl4SpecA64.userVtop < v.bv ↔ v > fl4_abi.consts.USER_TOP := by
  have hU : fl4_abi.consts.USER_TOP.val = 140737488355327 := by unfold fl4_abi.consts.USER_TOP; rfl
  have hV : Fl4SpecA64.userVtop.toNat = 140737488355327 := by
    unfold Fl4SpecA64.userVtop Fl4SpecA64.fl4UserVtop; rfl
  rw [BitVec.lt_def, hV]
  constructor
  · intro h
    show fl4_abi.consts.USER_TOP.val < v.val
    rw [hU]; exact h
  · intro h
    have h' : fl4_abi.consts.USER_TOP.val < v.val := h
    rw [hU] at h'; exact h'

/-- A value below 2^47 is canonical (A64 P1's cap encoding). -/
theorem canon_ltA {p : U64} (h : p.val < 2 ^ 47) : CapRt.Canonical p := by
  left
  intro j hj hj'
  rw [BitVec.getElem_eq_testBit_toNat]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hj'))

/-- The mask of a level's shift (`pt_bits_left`), for the levels a table can be mapped at. -/
theorem mask_lvA {l : Nat} (h1 : 1 ≤ l) (h3 : l ≤ 3) :
    (Fl4SpecA64.mask (12 + 9 * l) : BitVec 64) = BitVec.ofNat 64 (2 ^ (12 + 9 * l) - 1) := by
  interval_cases l <;> decide

/-! ## The new table joins the Stage-1 tables -/

/-- `PteRelA` is monotone in the tables and reads `Lv` only at a related table. -/
theorem PteRelA.monoA {Tb Tb' : Set U64} {Lv Lv' : U64 → Nat} {k : Nat} {w : U64} {pte : Fl4SpecA64.PTE}
    (h : PteRelA Tb Lv k w pte) (hT : Tb ⊆ Tb') (hL : ∀ q ∈ Tb, Lv' q = Lv q) : PteRelA Tb' Lv' k w pte := by
  cases pte with
  | invalidPTE => exact h
  | pageTablePTE ppn =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h2, h3, h4, h5, hT h6, by rw [hL _ h6]; exact h7⟩
  | pagePTE a sm at' r => exact h

/-- **An unmapped page table** (decode-site hypothesis, module docstring). -/
structure UnmPtA (Tb Y OS T : Set U64) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) (ptr : U64) : Prop where
  nt : ptr ∉ Tb
  al : 4096 ∣ ptr.val
  ytb : ∀ y ∈ Y, wa y 4096#u64 ≠ ptr
  pa : (core.num.U64.wrapping_sub ptr layout.PPTR_BASE).val < 2 ^ 44
  inv : ∀ i : U64, i.val < 512 → dBitA (mem (peAF ptr i)) 0 = false
  os : ∀ i : U64, i.val < 512 → ¬ InOS OS (peAF ptr i)
  tcb : ∀ i : U64, i.val < 512 → ∀ t ∈ T, (peAF ptr i).val < t.val ∨ t.val + 4096 ≤ (peAF ptr i).val
  spec : ∃ t, σ.kheap (specPtr ptr) = some (.archObj (.pageTable t)) ∧ Fl4SpecA64.ptType t = .normalPtT ∧
    ∀ i : U64, i.val < 512 → Fl4SpecA64.ptApply t i.bv = .invalidPTE

section add
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {ksb : U64} {σ : Fl4SpecA64.State Unit}

/-- **The new table joins `Tb` at depth `n`** (module docstring). -/
theorem VsRelA.addPtA {mem : U64 → U64} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {ptr : U64} (hnt : ptr ∉ Tb)
    (hal : 4096 ∣ ptr.val) (hy : ∀ y ∈ Y, wa y 4096#u64 ≠ ptr)
    (hinv : ∀ i : U64, i.val < 512 → dBitA (mem (peAF ptr i)) 0 = false) {t : Fl4SpecA64.PT}
    (hk : σ.kheap (specPtr ptr) = some (.archObj (.pageTable t))) (ht : Fl4SpecA64.ptType t = .normalPtT)
    (he : ∀ i : U64, i.val < 512 → Fl4SpecA64.ptApply t i.bv = .invalidPTE) {n : Nat} (hn1 : 0 < n) (hn3 : n ≤ 3) :
    VsRelA Pp (insert ptr Tb) (Function.update Lv ptr n) X Y mem ksb σ := by
  have hL : ∀ q ∈ Tb, Function.update Lv ptr n q = Lv q := fun q hq =>
    Function.update_of_ne (fun (e : q = ptr) => hnt (by rw [← e]; exact hq)) _ _
  have hsub : Tb ⊆ insert ptr Tb := Set.subset_insert _ _
  have hPath : ∀ {tag sh q}, VsPathA Pp (insert ptr Tb) Y mem ksb tag sh q → VsPathA Pp Tb Y mem ksb tag sh q := by
    intro tag sh q hpth
    induction hpth with
    | @native asid raw ha htag _ =>
      obtain ⟨pool, hpool, hactP, lo, hlo, hw, hrne⟩ := ha.activePool
      have hk0 := R.kind pool hpool hactP lo hlo
      rw [hw] at hk0
      rcases hk0 with rfl | ⟨-, htb, -⟩ | ⟨h1, -⟩ | ⟨h2, -⟩
      · exact absurd rfl hrne
      · rw [untagA_of htag] at htb
        exact .native ha htag htb
      · omega
      · omega
    | high ha htag hy' => exact .high ha htag hy'
    | @child tag tb i sh _ _ h12 hi h3 ih =>
      have htY : tb ∈ Tb ∨ ∃ y ∈ Y, tb = wa y 4096#u64 := by
        rcases (R.path_props ih).2 with ⟨htb, -⟩ | ⟨-, -, y, hy', -, hq⟩
        · exact Or.inl htb
        · exact Or.inr ⟨y, hy', hq⟩
      exact .child ih htY h12 hi h3
  have hReach : ∀ {q}, VsReachA Pp (insert ptr Tb) Y mem ksb q → VsReachA Pp Tb Y mem ksb q := by
    rintro q ⟨tag, sh, htag, hpth⟩
    exact ⟨tag, sh, htag, hPath hpth⟩
  refine ⟨R.table, R.tmem, R.pool, fun q hq ha lo hl => ?_, R.asid0, fun q hq => ?_, fun y hy' => ?_, fun q hq => ?_,
    fun q hq => ?_, R.pal, R.yal, fun y hy' => ?_⟩
  · rcases R.kind q hq ha lo hl with h | ⟨h1, h2, h3⟩ | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, hsub h2, by rw [hL _ h2]; exact h3⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases Set.mem_insert_iff.1 hq with rfl | hq
    · refine ⟨t, hk, ?_, fun _ i hi => ?_⟩
      · rw [ht, Function.update_self]
        unfold ptTyA; rw [if_neg (by omega)]
      · rw [Function.update_self, he i hi]
        exact hinv i hi
    · obtain ⟨t0, hk0, ht0, hr⟩ := R.pt q hq
      exact ⟨t0, hk0, by rw [hL q hq]; exact ht0,
        fun hrc i hi => by rw [hL q hq]; exact (hr (hReach hrc) i hi).monoA hsub hL⟩
  · obtain ⟨l1, hk1, hr⟩ := R.high y hy'
    exact ⟨l1, hk1, fun ha i hi => (hr ha i hi).monoA hsub hL⟩
  · rcases Set.mem_insert_iff.1 hq with rfl | hq
    · rw [Function.update_self]; exact hn3
    · rw [hL q hq]; exact R.lv q hq
  · rcases Set.mem_insert_iff.1 hq with rfl | hq
    · exact hal
    · exact R.al q hq
  · rintro (h | h)
    · exact hy y hy' h
    · exact R.ytb y hy' h

/-- `VsRelA` across a machine-state-only spec step. -/
theorem VsRelA.of_msA {mem : U64 → U64} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {σ' : Fl4SpecA64.State Unit}
    (h : MsA σ σ') : VsRelA Pp Tb Lv X Y mem ksb σ' := by
  obtain ⟨ms, rfl⟩ := h
  exact ⟨R.table, R.tmem, R.pool, R.kind, R.asid0, R.pt, R.high, R.lv, R.al, R.pal, R.yal, R.ytb⟩

end add

/-! ## The lookups -/

section look
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : Fl4SpecA64.State Unit}

/-- `find_asid_raw`'s errors are `InvalidRoot`. -/
theorem find_asid_raw_errA (s : S) {asid : U64} (h16 : asid.val < 65536) :
    vspace.find_asid_raw st s asid ⦃ r => ∀ e, r = .Err e → e = .InvalidRoot ⦄ := by
  unfold vspace.find_asid_raw
  obtain ⟨i, ei, vi⟩ := shrA asid 16#u64 65536 (by decide) rfl
  rw [asidBitsA, ei]
  simp only [bind_ok]
  have hi0 : i = 0#u64 := UScalar.eq_of_val_eq (by rw [vi]; exact (Nat.div_eq_of_lt h16).trans rfl)
  subst hi0
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨i1, e1, -⟩ := shrA asid 9#u64 512 (by decide) rfl
  rw [asidLowA, e1]
  simp only [bind_ok]
  rw [asid_table_eq]
  simp only [bind_ok]
  by_cases hp : L.mem s (atAF (L.ksb s) (i1 &&& 127#u64)) = 0#u64
  · rw [if_pos hp]
    exact (WP.spec_ok _).2 fun e h => by injection h with h; exact h.symm
  · rw [if_neg hp]
    simp only [lift, bind_ok, L.read_eq]
    by_cases hr : L.mem s (wa (L.mem s (atAF (L.ksb s) (i1 &&& 127#u64)))
        (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) = 0#u64
    · rw [if_pos hr]
      exact (WP.spec_ok _).2 fun e h => by injection h with h; exact h.symm
    · rw [if_neg hr]
      exact (WP.spec_ok _).2 fun e h => by cases h

/-- `find_asid`'s answers on the Stage-1 tables (module docstring). -/
def FindTbA (Tb : Set U64) (Lv : U64 → Nat) : core.result.Result U64 error.LookupFault → Prop
  | .Ok w => w ∈ Tb ∧ Lv w = 0
  | .Err e => e = .InvalidRoot

/-- **`find_asid`: an error is `InvalidRoot`, a root a Stage-1 root of `Tb`** (module docstring). -/
theorem find_asid_tbA {s : S} (hR : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) {asid : U64}
    (h16 : asid.val < 65536) : vspace.find_asid st s asid ⦃ r => FindTbA Tb Lv r ⦄ := by
  unfold vspace.find_asid
  refine WP.spec_bind (WP.spec_and (find_asid_rawA hR h16) (find_asid_raw_errA s h16)) fun r ⟨hr, he⟩ => ?_
  rcases r with w | e
  · obtain ⟨-, hw0, hk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, rtag, rs1]
    split
    · exact (WP.spec_ok _).2 rfl
    · rename_i hz
      have ht0 : tagA w = 0 := (tag_iffA w).1 (by apply UScalar.eq_of_val_eq; simpa using hz)
      refine (WP.spec_ok _).2 ?_
      rcases hk with h | ⟨-, hT, hL⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h hw0
      · rw [untagA_of ht0] at hT hL; exact ⟨hT, hL⟩
      · omega
      · omega
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 (he e rfl)

end look

/-! ## The spec side -/

section spec
open Fl4Spec Fl4SpecA64

/-- l4v's hooked `find_vspace_for_asid` answers `InvalidRoot` when the ASID names no root or an FL4 root. -/
theorem findVs_errA {σ : State Unit} {a : Asid}
    (h : ∀ p, vspaceForAsid a σ = some p → rootKindAt σ p ≠ .stage1) :
    (findVspaceForAsid (Z := Unit) a).run σ = ({(.error .invalidRoot, σ)}, False) := by
  cases hv : vspaceForAsid a σ with
  | none => exact findVs_noneA hv
  | some r =>
    have hx := h r hv
    obtain ⟨o, ho⟩ : ∃ o, σ.kheap r = some (.archObj (.ext o)) := by
      cases he : extObjAt σ r with
      | none => exact absurd (by simp [rootKindAt, he]) hx
      | some o =>
        unfold extObjAt at he
        split at he
        · rename_i o' heq; exact ⟨o', heq⟩
        · cases he
    unfold findVspaceForAsid
    rw [runA_bind_ok (liftE_runA (show NonDet.gets (vspaceForAsid (Z := Unit) a) σ =
      ({(vspaceForAsid a σ, σ)}, False) from rfl)), hv]
    refine (runA_bind_ok (liftE_runA (m := NonDet.gets _) rfl) _).trans ?_
    simp only [Option.filter_some, ho]
    rfl

theorem lefo_okA {α : Type} {m : LFMonad Unit α} {σ : State Unit} {a : α} (h : m.run σ = ({(.ok a, σ)}, False)) :
    (lookupErrorOnFailure (Z := Unit) false m).run σ = ({(.ok a, σ)}, False) :=
  run_handleE_okA h

theorem lefo_errA {α : Type} {m : LFMonad Unit α} {σ : State Unit} {e : LookupFailure}
    (h : m.run σ = ({(.error e, σ)}, False)) :
    (lookupErrorOnFailure (Z := Unit) false m).run σ = ({(.error (.failedLookup false e), σ)}, False) := by
  unfold lookupErrorOnFailure
  rw [run_handleE_errA h]
  rfl

/-- **l4v's `decode_pt_inv_map` after the root compare** (module docstring). -/
def ptRestA (p : ObjRef) (t : PtType) (pt : ObjRef) (asid : Asid) (v : Data) (cte : CslotPtr) :
    SEMonad Unit ArchInvocation := do
  let (level, slot) ← NonDetE.liftE (NonDet.getsThe fun s : State Unit => ptLookupSlot pt v (ptesOf s))
  let oldPte ← NonDetE.liftE <| getPte (levelType level) slot
  NonDetE.whenE (ptBitsLeft level = pageBits ∨ oldPte ≠ .invalidPTE) <| NonDetE.throwError .deleteFirst
  let pte ← NonDetE.returnOk (PTE.pageTablePTE (ppnFromPptr p))
  let cap' ← NonDetE.returnOk (ArchCap.pageTableCap p t (some (asid, v &&& ~~~(mask (ptBitsLeft level)))))
  NonDetE.returnOk <| .invokePageTable <| .pageTableMap cap' cte pte slot level

/-- **l4v's `decode_pt_inv_map` after `check_vspace_root` and the `user_vtop` check** (module docstring). -/
def ptTailA (p : ObjRef) (t : PtType) (pt : ObjRef) (asid : Asid) (v : Data) (cte : CslotPtr) :
    SEMonad Unit ArchInvocation := do
  let pt' ← lookupErrorOnFailure false <| findVspaceForAsid asid
  NonDetE.whenE (pt' ≠ pt) <| NonDetE.throwError (.invalidCapability 1)
  ptRestA p t pt asid v cte

theorem ptInv_mapA {lbl : Data} (hl : invocationType lbl = .archInvocationLabel .armPageTableMap) (args : List Data)
    (cte : CslotPtr) (cap : ArchCap) (exs : List (Cap × CslotPtr)) :
    decodePageTableInvocation (Z := Unit) lbl args cte cap exs = decodePtInvMap lbl args cte cap exs := by
  unfold decodePageTableInvocation
  rw [if_pos hl]

theorem ptDec_truncA (lbl : Data) (args : List Data) (cte : CslotPtr) (p : ObjRef) (t : PtType)
    (md : Option (Asid × VSpaceRef)) (exs : List (Cap × CslotPtr)) (σ : State Unit)
    (h : ¬ (args.length > 1 ∧ exs.length > 0)) :
    (decodePtInvMap (Z := Unit) lbl args cte (.pageTableCap p t md) exs).run σ =
      ({(.error .truncatedMessage, σ)}, False) := by
  simp only [decodePtInvMap, if_neg h]; rfl

theorem ptDec_mappedA (lbl : Data) (args : List Data) (cte : CslotPtr) (p : ObjRef) (t : PtType)
    (md : Option (Asid × VSpaceRef)) (exs : List (Cap × CslotPtr)) (σ : State Unit)
    (h : args.length > 1 ∧ exs.length > 0) (hm : md ≠ none) :
    (decodePtInvMap (Z := Unit) lbl args cte (.pageTableCap p t md) exs).run σ =
      ({(.error (.invalidCapability 0), σ)}, False) := by
  simp only [decodePtInvMap, if_pos h, NonDetE.whenE, hm, ne_eq, not_false_eq_true, ↓reduceIte,
    NonDetE.throwError, ndE_throw_bindA]
  rfl

theorem checkRoot_noA {vc : Cap} (hv : ∀ pt asid x, vc ≠ .archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, x)))) :
    checkVspaceRoot (Z := Unit) vc 1 = NonDetE.throwError (.invalidCapability 1) := by
  unfold checkVspaceRoot
  split
  · exact absurd rfl (hv _ _ _)
  · rfl

theorem ptDec_noRootA (lbl v a1 : Data) (r : List Data) (cte : CslotPtr) (p : ObjRef) (t : PtType) (vc : Cap)
    (sl : CslotPtr) (rest : List (Cap × CslotPtr)) (σ : State Unit)
    (hv : ∀ pt asid x, vc ≠ .archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, x)))) :
    (decodePtInvMap (Z := Unit) lbl (v :: a1 :: r) cte (.pageTableCap p t none) ((vc, sl) :: rest)).run σ =
      ({(.error (.invalidCapability 1), σ)}, False) := by
  simp only [decodePtInvMap, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, and_self,
    ↓reduceIte, NonDetE.whenE, ne_eq, not_true_eq_false, ndE_pure_bindA, List.getElem?_cons_zero, the,
    checkRoot_noA hv, NonDetE.throwError, ndE_throw_bindA]
  rfl

theorem ptDec_topA (lbl v a1 : Data) (r : List Data) (cte : CslotPtr) (p : ObjRef) (t : PtType) (pt : ObjRef)
    (asid : Asid) (x : VSpaceRef) (sl : CslotPtr) (rest : List (Cap × CslotPtr)) (σ : State Unit)
    (hv : userVtop < v) :
    (decodePtInvMap (Z := Unit) lbl (v :: a1 :: r) cte (.pageTableCap p t none)
      ((.archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, x))), sl) :: rest)).run σ =
      ({(.error (.invalidArgument 0), σ)}, False) := by
  simp only [decodePtInvMap, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, and_self,
    ↓reduceIte, NonDetE.whenE, ne_eq, not_true_eq_false, ndE_pure_bindA, List.getElem?_cons_zero, the,
    checkVspaceRoot, NonDetE.returnOk, hv, NonDetE.throwError, ndE_throw_bindA]
  rfl

theorem ptDec_bodyA (lbl v a1 : Data) (r : List Data) (cte : CslotPtr) (p : ObjRef) (t : PtType) (pt : ObjRef)
    (asid : Asid) (x : VSpaceRef) (sl : CslotPtr) (rest : List (Cap × CslotPtr)) (σ : State Unit)
    (hv : ¬ userVtop < v) :
    (decodePtInvMap (Z := Unit) lbl (v :: a1 :: r) cte (.pageTableCap p t none)
      ((.archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, x))), sl) :: rest)).run σ =
      (ptTailA p t pt asid v cte).run σ := by
  simp only [decodePtInvMap, List.length_cons, gt_iff_lt, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, and_self,
    ↓reduceIte, NonDetE.whenE, ne_eq, not_true_eq_false, ndE_pure_bindA, List.getElem?_cons_zero, the,
    checkVspaceRoot, NonDetE.returnOk, hv, ptTailA, ptRestA]
  try rfl

/-- **l4v's tail after the root compare at a found slot** (module docstring). -/
theorem ptRest_runA {p : ObjRef} {t : PtType} {pt : ObjRef} {asid : Asid} {v : Data} {cte : CslotPtr}
    {σ : State Unit} {lv : VmLevel} {sl : ObjRef} {pte : PTE}
    (hL : ptLookupSlot pt v (ptesOf σ) = some (lv, sl)) (hP : getPte (Z := Unit) (levelType lv) sl σ = ({(pte, σ)}, False)) :
    (ptRestA p t pt asid v cte).run σ =
      if ptBitsLeft lv = pageBits ∨ pte ≠ .invalidPTE then ({(.error .deleteFirst, σ)}, False)
      else ({(.ok (.invokePageTable (.pageTableMap (.pageTableCap p t (some (asid, v &&& ~~~(mask (ptBitsLeft lv)))))
        cte (.pageTablePTE (ppnFromPptr p)) sl lv)), σ)}, False) := by
  unfold ptRestA
  rw [lfA_run_getsThe_bind (f := fun s : State Unit => ptLookupSlot pt v (ptesOf s)) (s := σ) hL]
  dsimp only
  rw [run_bind_okA (run_liftEA hP)]
  by_cases hc : ptBitsLeft lv = pageBits ∨ pte ≠ .invalidPTE
  · rw [if_pos hc]
    simp only [NonDetE.whenE, hc, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]
    rfl
  · rw [if_neg hc]
    simp only [NonDetE.whenE, hc, ↓reduceIte, ndE_pure_bindA, NonDetE.returnOk]
    rfl

end spec

/-! ## FL4's `check_vspace` -/

/-- Errors of the VSpace decodes (module docstring): `SysErrRelA`, or `InvalidCapability` (no CNode decode raises
it). -/
def VsErrRelA (e : error.Exc) (e' : Fl4SpecA64.SyscallError) : Prop :=
  SysErrRelA e e' ∨ ∃ n : U64, e = .Sys (.InvalidCapability n) ∧ e' = .invalidCapability n.val

/-- What `check_vspace` of a mapped `Pml4` cap says against l4v (module docstring). -/
def ChkRelA (Tb : Set U64) (Lv : U64 → Nat) (σ : Fl4SpecA64.State Unit) (r asid : U64) (p : Fl4SpecA64.ObjRef)
    (t : Fl4SpecA64.PtType) (v : Fl4SpecA64.Data) (cte : Fl4SpecA64.CslotPtr) :
    core.result.Result (U64 × U64) error.Exc → Prop
  | .Ok x => x = (r, asid) ∧ r ∈ Tb ∧ Lv r = 0 ∧
      (ptTailA p t (specPtr r) (asidOfA asid) v cte).run σ = (ptRestA p t (specPtr r) (asidOfA asid) v cte).run σ ∧
      Fl4SpecA64.vspaceForAsid (asidOfA asid) σ = some (specPtr r)
  | .Err e => ∃ e', (ptTailA p t (specPtr r) (asidOfA asid) v cte).run σ = ({(.error e', σ)}, False) ∧ VsErrRelA e e'

section chk
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : Fl4SpecA64.State Unit}

/-- **`check_vspace` against l4v's root check** (module docstring). -/
theorem check_vspaceA {s : S} (hR : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {r asid : U64} (h16 : asid.val < 65536) (p : Fl4SpecA64.ObjRef) (t : Fl4SpecA64.PtType) (v : Fl4SpecA64.Data)
    (cte : Fl4SpecA64.CslotPtr) :
    vspace.check_vspace st s (.Pml4 r true asid) 1#u64 ⦃ res => ChkRelA Tb Lv σ r asid p t v cte res ⦄ := by
  simp only [vspace.check_vspace, ↓reduceIte, vspace.find_vspace_for_asid]
  refine WP.spec_bind (WP.spec_and (find_asid_findA hR hX h16) (find_asid_tbA hR h16)) fun res ⟨hf, ht⟩ => ?_
  rcases res with w | e
  · obtain ⟨hv, hk⟩ := hf
    obtain ⟨hwT, hwL⟩ := ht
    have hrun : (Fl4SpecA64.lookupErrorOnFailure (Z := Unit) false
        (Fl4SpecA64.findVspaceForAsid (asidOfA asid))).run σ = ({(.ok (specPtr w), σ)}, False) :=
      lefo_okA (findVs_runA hv hk)
    by_cases hw : w = r
    · subst hw
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine (WP.spec_ok _).2 ⟨rfl, hwT, hwL, ?_, hv⟩
      unfold ptTailA
      rw [run_bind_okA hrun, run_bind_okA (run_whenE_falseA (by simp) _ _)]
    · have hb : (w != r) = true := by simpa using hw
      simp only [hb, ↓reduceIte, error.invalid_cap]
      refine (WP.spec_ok _).2 ⟨.invalidCapability 1, ?_, Or.inr ⟨1#u64, rfl, rfl⟩⟩
      unfold ptTailA
      rw [run_bind_okA hrun]
      have hne : specPtr w ≠ specPtr r := fun e => hw (specPtr_inj e)
      simp only [Fl4Spec.NonDetE.whenE, hne, ne_eq, not_false_eq_true, ↓reduceIte, Fl4Spec.NonDetE.throwError,
        ndE_throw_bindA]
      rfl
  · have he : e = .InvalidRoot := ht
    subst he
    simp only
    refine (WP.spec_ok _).2 ⟨.failedLookup false .invalidRoot, ?_, Or.inl ⟨rfl, trivial⟩⟩
    unfold ptTailA
    rw [run_bind_errorA (lefo_errA (m := Fl4SpecA64.findVspaceForAsid (asidOfA asid)) (findVs_errA hf))]

end chk

/-! ## The refinement -/

section top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The outcome of the page-table map against the spec decode's run `D` at `σ`** (module docstring; x86
`pt_map_rel`'s post, the VSpace part). -/
def PtMapPostA (Z : XSetsA) (ptr : U64) (σ : Fl4SpecA64.State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.ArchInvocation × Fl4SpecA64.State Unit) × Prop)
    (s : S) (a : A) : core.result.Result Unit error.Exc × S × A → Prop
  | (.Err e, s', a') => s' = s ∧ a' = a ∧ ∃ e', D = ({(.error e', σ)}, False) ∧ VsErrRelA e e'
  | (.Ok (), s', a') => a' = a ∧ ∃ iv, D = ({(.ok (.invokePageTable iv), σ)}, False) ∧ ∃ σ1,
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ ∃ σ' n,
        ((), σ') ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) iv σ1).1 ∧
        VsRelA Z.Pp (insert ptr Z.S1) (Function.update Z.Lv ptr n) Z.X Z.Y (L.mem s') (L.ksb s') σ'

/-- (gen 22) **`PtMapPostA` with the lift's obligation** (`MapJA`, `P3/VsTabJA`; the extra condition is ruling (c)'s
`ptr ∉ S2PgE Z.X Z.T2 ∧ ptr ∉ Z.Y`): the post `pt_map_refinesGA` proves, `pt_map_refinesA` / `pt_map_jA` read. -/
def PtMapPostGA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (sl : U64) (m : Fl4SpecA64.McState) (ptr : U64)
    (σ : Fl4SpecA64.State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.ArchInvocation × Fl4SpecA64.State Unit) × Prop)
    (s : S) (a : A) : core.result.Result Unit error.Exc × S × A → Prop
  | (.Err e, s', a') => s' = s ∧ a' = a ∧ ∃ e', D = ({(.error e', σ)}, False) ∧ VsErrRelA e e'
  | (.Ok (), s', a') => a' = a ∧ ∃ iv, D = ({(.ok (.invokePageTable iv), σ)}, False) ∧ ∃ σ1,
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ ∃ σ' n,
        ((), σ') ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) iv σ1).1 ∧
        VsRelA Z.Pp (insert ptr Z.S1) (Function.update Z.Lv ptr n) Z.X Z.Y (L.mem s') (L.ksb s') σ' ∧
        1 ≤ n ∧ ∃ asid va, MapJA (L := L) AR Z OS m s (ptr ∉ S2PgE Z.X Z.T2 ∧ ptr ∉ Z.Y)
          { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr n } s' a σ' sl (.PageTable ptr true asid va)

theorem PtMapPostGA.weakA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {sl : U64} {m : Fl4SpecA64.McState}
    {ptr : U64} {σ : Fl4SpecA64.State Unit}
    {D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.ArchInvocation × Fl4SpecA64.State Unit) × Prop}
    {s : S} {a : A} : ∀ {res}, PtMapPostGA (L := L) AR Z OS sl m ptr σ D s a res → PtMapPostA (L := L) Z ptr σ D s a res
  | (.Err _, _, _), h => h
  | (.Ok (), _, _), ⟨h1, iv, h2, σ1, h3, σ', n, h4, h5, _⟩ => ⟨h1, iv, h2, σ1, h3, σ', n, h4, h5⟩

theorem extra0_eqA {ex : Aeneas.Std.Array obj.Slot 3#usize} {x0 : U64}
    (hx0 : Aeneas.Std.Array.index_usize ex 0#usize = ok x0) :
    vspace.extra ex 0#usize = ok (if x0 = 0#u64 then none else some x0) := by
  unfold vspace.extra
  split
  · rename_i h; exfalso; simp at h <;> scalar_tac
  · rw [hx0, bind_ok]
    simp only [obj.Slot.is_null, bind_ok]
    by_cases h : x0 = 0#u64 <;> simp [h]

/-- A related cap that is no mapped `Pml4`, `Ept` or `HighVSpace` cap is no mapped l4v VSpace-root cap. -/
theorem absCap_noRootA {vc : capability.Cap} (hr : ∀ r asid, vc ≠ .Pml4 r true asid)
    (hE : ∀ p l mp asid va, vc ≠ .Ept p l mp asid va) (hH : ∀ p mp asid, vc ≠ .HighVSpace p mp asid) :
    ∀ pt asid x, absCapA vc ≠ .archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, x))) := by
  intro pt asid x h
  cases vc with
  | Pml4 r m a =>
    cases m
    · simp [absCapA, mapDataA] at h
    · exact hr r a rfl
  | Frame p sz r dev m ept asid va =>
    simp only [absCapA, absFrameE] at h
    split at h <;> cases h
  | Ept p l mp asid va => exact hE p l mp asid va rfl
  | HighVSpace p mp asid => exact hH p mp asid rfl
  | _ => simp [absCapA] at h

/-- FL4's root tests on a cap that is no mapped `Pml4`, `Ept` or `HighVSpace` cap: not a high window, not a valid
root. -/
theorem noRoot_testsA {vc : capability.Cap} (hr : ∀ r asid, vc ≠ .Pml4 r true asid)
    (hE : ∀ p l mp asid va, vc ≠ .Ept p l mp asid va) :
    vspace.is_valid_vtable_root vc = ok false := by
  cases vc with
  | Pml4 r m a =>
    cases m
    · rfl
    · exact absurd rfl (hr r a)
  | Ept p l mp asid va => exact absurd rfl (hE p l mp asid va)
  | _ => rfl

/-- `(w & 1) != 0` is the valid bit. -/
theorem valid_bitA (w : U64) : ((w &&& 1#u64) != 0#u64) = dBitA w 0 := by
  rw [dBitA_eq]
  have h1 : (w &&& 1#u64).val = w.val % 2 := and_maskA w 1 _ rfl
  have z : (0#u64 : U64).val = 0 := rfl
  by_cases h : w.val % 2 = 1
  · have hn : (w &&& 1#u64) ≠ 0#u64 := fun e => by rw [e] at h1; omega
    simp [hn, h]
  · have hz : (w &&& 1#u64) = 0#u64 := UScalar.eq_of_val_eq (by rw [h1, z]; omega)
    simp [hz, h]

/-- A related descriptor is `InvalidPTE` exactly when its valid bit is clear. -/
theorem pteRel_invA {Tb : Set U64} {Lv : U64 → Nat} {k : Nat} {w : U64} {pte : Fl4SpecA64.PTE}
    (h : PteRelA Tb Lv k w pte) : pte = .invalidPTE ↔ dBitA w 0 = false := by
  cases pte with
  | invalidPTE => exact ⟨fun _ => h, fun _ => rfl⟩
  | pageTablePTE _ => exact ⟨fun e => (by cases e), fun e => (by rw [h.2.1] at e; cases e)⟩
  | pagePTE _ _ _ _ => exact ⟨fun e => (by cases e), fun e => (by rw [h.2.2.1] at e; cases e)⟩

/-- `2^sh - 1` as FL4 computes it (`wrapping_sub (1 << sh) 1`). -/
theorem ws1A (sh : U64) (hs : sh.val < 64) :
    core.num.U64.wrapping_sub ⟨(1#u64 : U64).bv <<< sh.val⟩ 1#u64 = ⟨BitVec.ofNat 64 (2 ^ sh.val - 1)⟩ := by
  have hp : 2 ^ sh.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs
  have hp1 : 1 ≤ 2 ^ sh.val := Nat.one_le_two_pow
  have hx : (⟨(1#u64 : U64).bv <<< sh.val⟩ : U64).val = 2 ^ sh.val := by
    show ((1#u64 : U64).bv <<< sh.val).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#u64 : U64).bv.toNat = 1 from rfl, Nat.one_mul]
    exact Nat.mod_eq_of_lt hp
  apply UScalar.eq_of_val_eq
  generalize (⟨(1#u64 : U64).bv <<< sh.val⟩ : U64) = x at hx
  show _ = (BitVec.ofNat 64 (2 ^ sh.val - 1)).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits, hx]
  omega

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 4000000 in
/-- **Stage-1 `ARMPageTableMap` refines l4v** (module docstring; x86 `pt_map_rel`). -/
theorem pt_map_refinesGA (ar : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    {ptr asid0 va0 : U64} {mp : Bool} (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr mp asid0 va0)
    (hPC : PtCapInA Z (L.mem s))
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr)
    (slbl : Fl4SpecA64.Data) (hl : Fl4SpecA64.invocationType slbl = .archInvocationLabel .armPageTableMap)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap length (cslotAddrA cte)
      (.PageTable ptr mp asid0 va0) buf extra ⦃ res => PtMapPostGA (L := L) AR Z OS (cslotAddrA cte) m ptr σ
        ((Fl4SpecA64.decodePageTableInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
          (.pageTableCap (specPtr ptr) .normalPtT (mapDataA mp asid0 va0)) exs).run σ) s a res ⦄ := by
  rw [ptInv_mapA hl]
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  have hne : ¬ fl4_abi.label.ARMPageTableMap = fl4_abi.label.ARMPageTableUnmap := by
    unfold fl4_abi.label.ARMPageTableMap fl4_abi.label.ARMPageTableUnmap; decide
  unfold vspace.decode_page_table
  simp only [hct, bind_ok, hne, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, extra0_eqA hx0]
  rcases hex with ⟨rfl, hnil⟩ | ⟨hx0n, -, vc', vrest, hvc', hmap⟩
  · -- no extra cap
    have he : exs = [] := List.map_eq_nil_iff.1 hnil
    subst he
    rw [if_pos rfl]
    simp only [error.truncated, bind_ok, WP.spec_ok]
    exact ⟨rfl, rfl, .truncatedMessage, ptDec_truncA _ _ _ _ _ _ _ σ (fun ⟨_, h⟩ => by simp at h), Or.inl trivial⟩
  rw [if_neg hx0n]
  obtain ⟨⟨vc'', xsl⟩, rest, rfl⟩ : ∃ e rest, exs = e :: rest := by
    cases exs with
    | nil => simp at hmap
    | cons e rest => exact ⟨e, rest, rfl⟩
  simp only [List.map_cons, List.cons.injEq] at hmap
  obtain ⟨rfl, -⟩ := hmap
  dsimp only
  by_cases h2 : length >= 2#u64
  swap
  · rw [if_neg h2]
    simp only [error.truncated, bind_ok, WP.spec_ok]
    refine ⟨rfl, rfl, .truncatedMessage, ptDec_truncA _ _ _ _ _ _ _ σ (fun ⟨h, _⟩ => h2 ?_), Or.inl trivial⟩
    simp only [List.length_map] at h
    scalar_tac
  rw [if_pos h2]
  have h2' : 2 ≤ args.length := by
    have : 2 ≤ length.val := by scalar_tac
    omega
  obtain ⟨a0, a1, r', rfl⟩ : ∃ a0 a1 r', args = a0 :: a1 :: r' := by
    match args, h2' with
    | a0 :: a1 :: r', _ => exact ⟨_, _, _, rfl⟩
  simp only [List.map_cons]
  cases mp
  swap
  · -- a mapped page-table cap
    simp only [↓reduceIte, error.invalid_cap, bind_ok, WP.spec_ok]
    exact ⟨rfl, rfl, .invalidCapability 0, ptDec_mappedA _ _ _ _ _ _ _ σ (by simp) (by simp [mapDataA]),
      Or.inr ⟨0#u64, rfl, rfl⟩⟩
  rw [show mapDataA false asid0 va0 = none from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, hargs 0#u64 a0 (by simp), capA_eq, bind_ok]
  simp only [capAtA_eq] at hvc' hS1 hHi
  generalize capA st s x0 = vc at hvc' hS1 hHi ⊢
  have nonroot : ∀ (vc : capability.Cap), CapRelA vc vc'' → (∀ r asid, vc ≠ .Pml4 r true asid) →
      (∀ p l mp asid va, vc ≠ .Ept p l mp asid va) → (∀ p mp asid, vc ≠ .HighVSpace p mp asid) →
      ∃ e', (Fl4SpecA64.decodePtInvMap (Z := Unit) slbl (a0.bv :: a1.bv :: List.map UScalar.bv r') cte
        (.pageTableCap (specPtr ptr) .normalPtT none) ((vc'', xsl) :: rest)).run σ = ({(.error e', σ)}, False) ∧
        VsErrRelA (.Sys (.InvalidCapability 1#u64)) e' := fun vc hr h1 h2 h3 =>
    ⟨.invalidCapability 1, ptDec_noRootA _ _ _ _ _ _ _ _ _ _ σ (by
      cases vc with
      | PageTable p m asid va =>
        cases m
        · rw [← hr.2]; exact absCap_noRootA h1 h2 h3
        · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp hr.2; intro _ _ _ h; cases h
      | _ => rw [← hr.2]; exact absCap_noRootA h1 h2 h3),
      Or.inr ⟨1#u64, rfl, rfl⟩⟩
  cases vc with
  | Ept p l mp' asid va => exact absurd rfl (hS1 p l mp' asid va)
  | HighVSpace p mp' asid => exact absurd rfl (hHi p mp' asid)
  | Pml4 r0 mr asid1 =>
    cases mr
    · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, vspace.is_valid_vtable_root, error.invalid_cap,
        WP.spec_ok]
      obtain ⟨e', h1, h2⟩ := nonroot _ hvc' (by simp) (by simp) (by simp)
      exact ⟨rfl, rfl, e', h1, h2⟩
    -- the main path: a mapped Stage-1 root cap
    have hwf : asid1.val < 2 ^ 16 := hvc'.1
    have hvc'' : vc'' = .archObjectCap (.pageTableCap (specPtr r0) .vsRootPtT
        (some (asidOfA asid1, (0#u64 : U64).bv))) := hvc'.2.symm
    subst hvc''
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, vspace.is_valid_vtable_root, eq_self]
    by_cases htop : a0 > fl4_abi.consts.USER_TOP
    · rw [if_pos htop]
      simp only [error.invalid_arg, bind_ok, WP.spec_ok]
      exact ⟨rfl, rfl, .invalidArgument 0, ptDec_topA _ _ _ _ _ _ _ _ _ _ _ _ σ ((top_iffA a0).2 htop), Or.inl rfl⟩
    rw [if_neg htop, ptDec_bodyA _ _ _ _ _ _ _ _ _ _ _ _ σ (fun h => htop ((top_iffA a0).1 h))]
    have h16 : asid1.val < 65536 := lt_of_lt_of_eq hwf (by norm_num)
    refine WP.spec_bind (check_vspaceA E.j.1.vs E.j.2.2.1.obj (r := r0) h16 (specPtr ptr) .normalPtT a0.bv cte)
      fun res hres => ?_
    rcases res with ⟨rr, aa⟩ | e
    swap
    · obtain ⟨e', he', hrel⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok, WP.spec_ok]
      exact ⟨rfl, rfl, e', he', hrel⟩
    obtain ⟨he, hrT, hrL, hrun', hvRoot⟩ := hres
    simp only [Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    subst rr
    subst aa
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hrun']
    have R := E.j.1.vs
    obtain ⟨hKal, hS1A, -⟩ := E.vsLeafA
    have hreachR := vsReachA_of_vspaceForAsid R E.j.2.2.1.obj hrT hvRoot
    obtain ⟨lu, hlu, p, hp, l, hl3, hsh, hlv, hsl, -, hLs, hreachP⟩ :=
      spec_ex_fd (lookup_pt_slotA R hrT hrL hreachR a0)
    have hwk := lookup_walkA R hrT hrL hreachR a0
    rw [hlu, WP.spec_ok] at hwk
    obtain ⟨htagR, hactR⟩ := activeS1RootA R E.j.2.2.1.obj h16 hrT hvRoot
    refine WP.spec_bind (show vspace.lookup_pt_slot st s r0 a0 ⦃ x => x = lu ⦄ by rw [hlu, WP.spec_ok]) fun x hx => ?_
    subst x
    obtain ⟨tq, hkq, htq, hrq⟩ := R.pt p hp
    have hidx := idxA_lt a0 lu.shift
    have hpte := ptesOf_atA hkq (ptT := Fl4SpecA64.levelType (lvA l))
      (by rw [htq, levelType_lvA hl3]; congr 1; omega) (R.al_mod hp) hidx
    rw [← hsl] at hpte
    rw [ptRest_runA hLs (getPte_runA hpte)]
    have hpre : PteRelA Z.S1 Z.Lv (Z.Lv p) (L.mem s lu.slot) (Fl4SpecA64.ptApply tq (idxA a0 lu.shift).bv) := by
      rw [hsl]; exact hrq hreachP _ hidx
    have e12 : vspace.PAGE_BITS = 12#u64 := by unfold vspace.PAGE_BITS; rfl
    have v12 : (12#u64 : U64).val = 12 := rfl
    by_cases hl0 : l = 0
    · subst hl0
      have hpb : lu.shift = vspace.PAGE_BITS := by rw [e12]; exact UScalar.eq_of_val_eq (by rw [hsh, v12])
      rw [if_pos hpb, if_pos (Or.inl (by rw [ptBitsLeft_lvA (by omega)]; rfl))]
      exact (WP.spec_ok _).2 ⟨rfl, rfl, .deleteFirst, rfl, Or.inl trivial⟩
    have hpb : ¬ lu.shift = vspace.PAGE_BITS := fun e => hl0 (by
      have := congrArg UScalar.val e; rw [e12, hsh, v12] at this; omega)
    rw [if_neg hpb, L.read_eq, bind_ok, eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, bind_ok]
    simp only [lift, bind_ok, valid_bitA]
    have hb0 : ¬ Fl4SpecA64.ptBitsLeft (lvA l) = Fl4SpecA64.pageBits := by
      rw [ptBitsLeft_lvA hl3]; unfold Fl4SpecA64.pageBits; omega
    by_cases hv : dBitA (L.mem s lu.slot) 0 = true
    · rw [if_pos hv, if_pos (Or.inr fun e => by rw [(pteRel_invA hpre).1 e] at hv; cases hv)]
      exact (WP.spec_ok _).2 ⟨rfl, rfl, .deleteFirst, rfl, Or.inl trivial⟩
    have hv' : dBitA (L.mem s lu.slot) 0 = false := by simpa using hv
    rw [if_neg hv, if_neg (by rintro (h | h); exact hb0 h; exact h ((pteRel_invA hpre).2 hv'))]
    -- the base address
    have hs64 : lu.shift.val < 64 := by omega
    have e63 : (lu.shift &&& 63#u64) = lu.shift :=
      UScalar.eq_of_val_eq (by
        rw [and_maskA lu.shift 6 _ rfl]; exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega))
    rw [e63, CapRt.shl_u64_eq 1#u64 lu.shift hs64, bind_ok]
    try simp only [lift, bind_ok]
    rw [ws1A lu.shift hs64]
    generalize hbase : a0 &&& ~~~(⟨BitVec.ofNat 64 (2 ^ lu.shift.val - 1)⟩ : U64) = base
    have hbv : base.bv = a0.bv &&& ~~~(Fl4SpecA64.mask (Fl4SpecA64.ptBitsLeft (lvA l))) := by
      rw [← hbase, ptBitsLeft_lvA hl3, mask_lvA (by omega) hl3, ← hsh]; rfl
    have hU : fl4_abi.consts.USER_TOP.val = 140737488355327 := by unfold fl4_abi.consts.USER_TOP; rfl
    have ha0 : a0.val ≤ 140737488355327 := by
      have : ¬ fl4_abi.consts.USER_TOP.val < a0.val := htop
      omega
    have hbl : base.val < 2 ^ 47 := by
      rw [← hbase, UScalar.val_and]; exact lt_of_le_of_lt Nat.and_le_left (by omega)
    -- the restart and the cap write
    have hcanon : CapRt.Canonical ptr := by
      have h : CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
      rw [hcap] at h
      simp only [CapRt.EncWf] at h
      exact h.1
    have hEnc : CapRt.EncWf (.PageTable ptr true asid1 base) := by
      simp only [CapRt.EncWf]; exact ⟨hcanon, by omega, canon_ltA hbl⟩
    have hca : CapRelA (.PageTable ptr true asid1 base) (.archObjectCap (.pageTableCap (specPtr ptr)
        .normalPtT (some (asidOfA asid1, a0.bv &&& ~~~(Fl4SpecA64.mask (Fl4SpecA64.ptBitsLeft (lvA l))))))) := by
      exact ⟨hwf, rfl, rfl, Or.inl hbv⟩
    obtain ⟨xc, s2, σ2, hkx, hst, hset, hsc, hσ2, HS, hksb, R2, hcpu2, hw2, hJ2, hFr2⟩ :=
      restart_setcapJA E RS cte hab hos hEnc hca (hpt := Or.inl (PtSetA.map hcap))
    rw [hst, bind_ok, hsc, bind_ok]
    -- the new table at the written states
    have hpal : ptr.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd UP.al
    have hcurT : L.curW s ∈ H.tcbs := E.sq.curT
    have hta := E.sq.tcbs _ hcurT
    have sA : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
    have hmem2 : ∀ i : U64, i.val < 512 → L.mem s2 (peAF ptr i) = L.mem s (peAF ptr i) := by
      intro i hi
      have ha := peAF_alignedA hpal hi
      have hT := UP.tcb i hi
      have hnc : ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ (peAF ptr i) := by
        rintro (⟨t, ht, K, hK, he⟩ | ⟨hin, -⟩)
        · have hfit := (E.sq.tcbs t ht).fits
          simp only [Nat.reducePow] at hfit
          have := congrArg UScalar.val he
          rw [wa_valm] at this
          rcases hT t ht with h | h <;> omega
        · exact UP.os i hi hin
      have hns : stA (L.curW s) ≠ peAF ptr i := fun e => by
        have := congrArg UScalar.val e
        have e3 : (3328#u64 : U64).val = 3328 := rfl
        have hfit := hta.fits
        simp only [Nat.reducePow] at hfit
        rw [stA_eq, wa_valm, e3] at this
        rcases hT _ hcurT with h | h <;> omega
      rw [hw2.2.2 _ ha hnc, mem_wr_ne' sA ha hns]
    obtain ⟨tp, hkp, htp, hep⟩ := UP.spec
    have hkp1 : (stUpdA σ σ.curThread xc .restart).kheap (specPtr ptr) = some (.archObj (.pageTable tp)) :=
      stUpd_keep hkx hkp (fun _ h => by cases h)
    have hkp2 := HS.keep hkp1 (fun _ _ h => by cases h) (fun _ h => by cases h)
    have hpn : p ≠ ptr := fun e => UP.nt (by rw [← e]; exact hp)
    have hn3 : Z.Lv p + 1 ≤ 3 := by omega
    have R3 := R2.addPtA UP.nt UP.al UP.ytb (fun i hi => by rw [hmem2 i hi]; exact UP.inv i hi) hkp2 htp hep
      (n := Z.Lv p + 1) (by omega) hn3
    have hLp : Function.update Z.Lv ptr (Z.Lv p + 1) p = Z.Lv p := Function.update_of_ne hpn _ _
    -- `make_user_table` and the descriptor write
    rw [show layout.paddr ptr = ok (core.num.U64.wrapping_sub ptr layout.PPTR_BASE) from rfl, bind_ok]
    have hpa := UP.pa
    refine WP.spec_bind (s1tab_v _ (by rw [ws_valA]; omega) (by omega)) fun v ⟨hv3, hvm⟩ => ?_
    have hwr := pteRel_mutA (Tb := insert ptr Z.S1) (Lv := Function.update Z.Lv ptr (Z.Lv p + 1)) (k := Z.Lv p)
      (by omega) hv3 hvm hpa (Set.mem_insert _ _) (by rw [Function.update_self])
    have hwr' : PteRelA (insert ptr Z.S1) (Function.update Z.Lv ptr (Z.Lv p + 1))
        (Function.update Z.Lv ptr (Z.Lv p + 1) p) v (.pageTablePTE (Fl4SpecA64.ppnFromPptr (specPtr ptr))) := by
      rw [hLp]; exact hwr
    have hA : ¬ AsW (L.ksb s2) (peAF p (idxA a0 lu.shift)) := by rw [hksb]; exact hS1A p hp _ hidx
    have hK2 : Aligned (L.ksb s2) := by rw [hksb]; exact hKal
    have hdTab : dTabA v = ptr := by
      have hd : dAddrA v = core.num.U64.wrapping_sub ptr layout.PPTR_BASE := by
        rw [← hvm]; unfold vspace.ADDR_MASK dAddrA; rfl
      unfold dTabA; rw [hd, ← pptrBase_litA]; exact wa_ws ptr layout.PPTR_BASE
    obtain ⟨hwrite, σ3, hstore, R4, -⟩ := write_storePteA R3 (Set.mem_insert_of_mem _ hp) hidx hwr' hA hK2
      (fun _ _ => ⟨by rw [hdTab]; exact hpn.symm, fun j hj => ⟨by rw [hdTab, hmem2 j hj]; exact UP.inv j hj,
        fun t0 ht0 => by
          rw [hdTab, hkp2] at ht0
          cases ht0
          exact hep j hj⟩⟩)
    rw [hsl, hwrite, bind_ok]
    obtain ⟨-, ⟨⟨⟨⟩, σ4⟩, h4⟩, h4m⟩ := doMachineOp_okA (mop := Fl4SpecA64.cleanByVA_PoU
      (specPtr (peAF p (idxA a0 lu.shift))) (Fl4SpecA64.addrFromPPtr (specPtr (peAF p (idxA a0 lu.shift)))))
      (machineOpLift_okA _) σ3
    have hms : MsA σ3 σ4 := h4m _ h4
    have hMJ : MapJA (L := L) AR Z OS m s (ptr ∉ S2PgE Z.X Z.T2 ∧ ptr ∉ Z.Y)
        { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr (Z.Lv p + 1) }
        (L.wr s2 (peAF p (idxA a0 lu.shift)) v) a σ4 (cslotAddrA cte) (.PageTable ptr true asid1 base) := by
      intro hT hnul hTO hc
      have hco : capA st s (cslotAddrA cte) = .PageTable ptr false asid0 va0 := by rw [← capAtA_eq, hcap]
      obtain ⟨J2, hT2⟩ := hJ2 hT hnul (by simp) (by rw [hco]; simp)
        (by rw [hco]; exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => by cases h⟩)
        ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), trivial⟩
        (fun p' a' v' mp e => by cases e; exact Or.inr ⟨UP.nt, fun h => hc.1 (Or.inl h)⟩)
      obtain ⟨t', rfl⟩ := storePte_eqA R3 (Set.mem_insert_of_mem _ hp) hidx hstore
      have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := by
        obtain ⟨⟨Rp, Nt, extra', sp, P⟩, Y, hrun, hcur, hvs, hvc, hsub⟩ := RS; exact hsub
      have hfr : ∀ b, Aligned b → ¬ InOS OS b → (∀ t ∈ H.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val) →
          L.mem s2 b = L.mem s b := by
        intro b ha hnos htc
        have hnc : ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b := by
          rintro (⟨t, ht, K, hK, he⟩ | ⟨hin, -⟩)
          · have hfit := (E.sq.tcbs t ht).fits
            simp only [Nat.reducePow] at hfit
            have := congrArg UScalar.val he
            rw [wa_valm] at this
            rcases htc t ht with h | h <;> omega
          · exact hnos hin
        have hns : stA (L.curW s) ≠ b := fun e => by
          have := congrArg UScalar.val e
          have e3 : (3328#u64 : U64).val = 3328 := rfl
          have hfit := hta.fits
          simp only [Nat.reducePow] at hfit
          rw [stA_eq, wa_valm, e3] at this
          rcases htc _ hcurT with h | h <;> omega
        rw [hw2.2.2 _ ha hnc, mem_wr_ne' sA ha hns]
      have hN : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s2 c o) :=
        fun c hc o h1 h2 => by rw [nodeAt_ksb hksb]; exact bxi_nodes E.sys.ent.bxi c hc o h1 h2
      have hbase' : ∀ k, lu.shift.val ≤ k → walkIdx base k 512 = walkIdx a0 k 512 := fun k hk => by
        rw [← hbase]; exact walkIdx_baseA a0 lu.shift.val k hk
      have hwalk := hwk base hbase'
      rw [hsl] at hwalk hv'
      have hP : PoolKeepA Z.Pp σ2 σ4 := by
        obtain ⟨ms, hh⟩ := hms
        rw [hh]
        refine ⟨rfl, fun q hq => ?_⟩
        show (ptSetA σ2 (specPtr p) t').kheap (specPtr q) = _
        rw [ptSetA_kheap, if_neg]
        intro e
        have := specPtr_inj e
        subst this
        obtain ⟨_, h1, -⟩ := J2.1.vs.pool q hq
        obtain ⟨_, h2, -⟩ := J2.1.vs.pt q hp
        rw [h1] at h2; cases h2
      have hbal := peAF_alignedA (R.al_mod hp) hidx
      have hv3m : L.mem (L.wr s2 (peAF p (idxA a0 lu.shift)) v) (peAF p (idxA a0 lu.shift)) = v :=
        L.mem_wr_same hbal
      have VU := ptMap_vsuA (s3 := L.wr s2 (peAF p (idxA a0 lu.shift)) v) (σ3 := σ4) R E.ap.vs hfr J2 hksb
        (FootA.aligned J2.1 hN E.scAl E.ap.vcAl) hsub E.sys.ent.os hFr2 (hab.isSlot E.j.1.place) hPC UP.nt (fun h => hc.1 (Or.inl h)) hpal
        UP.ytb UP.inv hmem2 hp hidx ((hTO p hp).of_ksA hksb hcpu2) hv' hrT htagR hactR hwalk (L.ksb_wr _ _ _)
        (fun w hw hne => mem_wr_ne' hbal hw (Ne.symm hne)) hv3m hdTab hP
      exact map_finJA E J2 hT2 hksb hcpu2 hp (hTO p hp) hidx (L.ksb_wr _ _ _) (L.cpu_wr _ _ _)
        (fun w hw hne => mem_wr_ne' (peAF_alignedA (R.al_mod hp) hidx) hw (Ne.symm hne)) hms
        (fun q hq => (Set.mem_insert_iff.1 hq).elim (fun e => by subst e; exact Or.inr hc) Or.inl)
        (fun q hq hl => by
          have hne : q ≠ ptr := fun e => UP.nt (e ▸ hq)
          exact ⟨Set.mem_insert_of_mem _ hq, by rw [Function.update_of_ne hne]; exact hl⟩)
        (R4.of_msA hms) VU hFr2 hos
    refine (WP.spec_ok _).2 ⟨rfl, _, rfl, _, hset, σ4, Z.Lv p + 1, ?_, R4.of_msA hms, by omega, asid1, base, hMJ⟩
    simp only [Fl4SpecA64.performPageTableInvocation, Fl4SpecA64.performPtInvMap, nd_bind_applyA,
      Set.mem_setOf_eq]
    refine ⟨((), _), hσ2, ?_⟩
    dsimp only
    have hlt : Fl4SpecA64.levelType (lvA l) = ptTyA (Function.update Z.Lv ptr (Z.Lv p + 1) p) := by
      rw [levelType_lvA hl3, hLp]; congr 1; omega
    rw [hlt, hstore]
    exact ⟨((), σ3), Set.mem_singleton _, h4⟩
  | _ =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, vspace.is_valid_vtable_root, error.invalid_cap, WP.spec_ok]
    obtain ⟨e', h1, h2⟩ := nonroot _ hvc' (by simp) (by simp) (by simp)
    exact ⟨rfl, rfl, e', h1, h2⟩

/-- **Stage-1 `ARMPageTableMap` refines l4v** (module docstring; x86 `pt_map_rel`): `pt_map_refinesGA`'s post
without the lift's obligation. -/
theorem pt_map_refinesA (ar : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {sp : U64}
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra sp) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    {ptr asid0 va0 : U64} {mp : Bool} (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr mp asid0 va0)
    (hPC : PtCapInA Z (L.mem s))
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr)
    (slbl : Fl4SpecA64.Data) (hl : Fl4SpecA64.invocationType slbl = .archInvocationLabel .armPageTableMap)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap length (cslotAddrA cte)
      (.PageTable ptr mp asid0 va0) buf extra ⦃ res => PtMapPostA (L := L) Z ptr σ
        ((Fl4SpecA64.decodePageTableInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
          (.pageTableCap (specPtr ptr) .normalPtT (mapDataA mp asid0 va0)) exs).run σ) s a res ⦄ :=
  WP.spec_mono (pt_map_refinesGA ar E ⟨⟨_, _, _, _, P⟩, Y, hrun, hcur, hvs, hvc, hsub⟩ cte hab hos hcap hPC UP slbl hl
    length buf args hlen hargs x0 hx0 exs hex hS1 hHi) fun _ h => PtMapPostGA.weakA h

end top

end

end Fl4ProofsA64.P3
