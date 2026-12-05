/-
P3 (aarch64, A64-P3 S3 gen 15, ruling 16:55Z item 4): **the abstract state at A64-Boot's post-`create_root_task`
witness `w1`** (`P1/BootW1`, the root task in FL4's kernel window since A64-Boot gen 9) and the VSpace half of the
joint relation there. The x86 counterpart is `JBoot`'s `w1` spec state.

* **`w1SA kb ib nc now mt sl`**: `w0`'s `bootSA` with the root task's objects added to the heap (`w1KA`): the root
  CNode `cnode 13 (rootCsA nc)` (`P3/JBootW1A`), the root TCB **`rootTcbA`** (`Running`, priority / MCP 255, its SC,
  its IPC buffer, its three caps `rtCapA`), the root SC **`rootScA now sl`** (bound to the root TCB, refills
  `(now, sl), (now, 0)`, `sc_refill_max` 2), the ASID pool **`w1PoolA`** (entry 1 = the VSpace root), the VSpace
  root and the level-1 / 2 / 3 tables (**`ptOfA`**, each entry **`pteOfA`** of FL4's descriptor word **`ptWA`**), and
  the 35 root frames as small data pages; `is_original_cap = w1OrigA`, the scheduler action `switchThread` the root
  TCB (FL4's core 0 `SCHED_ACTION`), the IRQ states FL4's `irqW`, ASID-table entry 0 the pool (`w1AsidA`).
* **`w1MA ib nc`** (`bootMA` with the root TCB's affinity core 0), **`w1ZA kb ib nc`** (the ghosts: `w1ThA`, the CDT
  ghost `⟨w1G nc, none⟩`, the TCBs / SCs of A64-Boot's `w1H`, pools `w1Pp`, Stage-1 tables `w1Tb`, depths `w1Lv`).
* **`w1SA_cs`**: `W1CsA` (gen 13's CSpace / CDT interface) holds at `w1SA`.
* **Descriptors** (`pteOfA`, `WordOkA`, **`pteOfA_rel`**): a word that is invalid, a table descriptor naming a table
  one level down, or a last-level page descriptor is `PteRelA` to its decoding; **`ptWA_ok`**: every word of `w1`'s
  four tables is such a word (the table entries by `w1_tabE_addr`, the 35 page entries by `w1_l3W_addr`: address bits
  `< 2^44`, A64-Boot gen 9).
* **`w1_vsRelA`** (`VsRelA w1Pp w1Tb w1Lv ∅ ∅` at `w1M` and the block `kb`: the walk ASID 1 → pool → root → 0 → 0 → 2
  → level 3), **`w1_specVsA`** (`SpecVsA`), **`w1_hwTieA`** (`HwTieA`: the current thread is still core 0's idle
  thread, so the ghost root is `bootHwA`, l4v's global user VSpace; the Stage-2 part vacuous).

w0 counterparts: `bootSA` / `bootMA` / `bootZA` (`P3/JBootA`), `boot_vsRelA` / `boot_specVsA` / `boot_hwTieA`
(`P3/VsBootA`). Hypotheses: `BootLayA` / `BootKsA` (w0's `hsc` / `hsk`, closed at the concrete layout) and
`BootLay1`. Named premises: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.JBootW1A
import Fl4ProofsA64.P3.VsBootA
import Fl4ProofsA64.P3.VsWalkA
import Fl4ProofsA64.P1.BootW1Win
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Descriptors as l4v's `pte` -/

/-- The attributes of a page descriptor as `PteAttrsA` reads them. -/
def attrsA (w : U64) : Fl4SpecA64.VMAttributes :=
  {a | (a = .execute ∧ dBitA w 54 = false) ∨ (a = .device ∧ attrIdxA w ≠ 0)}

/-- **A descriptor word as l4v's `pte` at depth `k`** (module docstring). -/
def pteOfA (k : Nat) (w : U64) : Fl4SpecA64.PTE :=
  if dBitA w 0 = false then .invalidPTE
  else if k < 3 ∧ dBitA w 1 = true then .pageTablePTE (ppnA w)
  else .pagePTE (pageBaseA w k) (decide (k = 3)) (attrsA w) (pteRightsA w)

theorem attrsA_rel (w : U64) : PteAttrsA w (attrsA w) where
  exec := by simp [attrsA]
  dev := by simp [attrsA]
  glob := by simp [attrsA]

/-- **The words `pteOfA` relates** (module docstring): invalid, a table descriptor naming a table of `Tb` one level
down, or a last-level page descriptor. -/
def WordOkA (Tb : Set U64) (Lv : U64 → Nat) (k : Nat) (w : U64) : Prop :=
  dBitA w 0 = false ∨ (k < 3 ∧ dBitA w 1 = true ∧ (dAddrA w).val < 2 ^ 44 ∧ dTabA w ∈ Tb ∧ Lv (dTabA w) = k + 1) ∨
    (k = 3 ∧ dBitA w 1 = true ∧ (dAddrA w).val < 2 ^ 44)

theorem pteOfA_rel {Tb : Set U64} {Lv : U64 → Nat} {k : Nat} {w : U64} (h : WordOkA Tb Lv k w) :
    PteRelA Tb Lv k w (pteOfA k w) := by
  by_cases h0 : dBitA w 0 = false
  · unfold pteOfA; rw [if_pos h0]; exact h0
  have h0' : dBitA w 0 = true := by simpa using h0
  rcases h with h | ⟨h1, h2, h3, h4, h5⟩ | ⟨rfl, h2, h3⟩
  · exact absurd h h0
  · unfold pteOfA; rw [if_neg h0, if_pos ⟨h1, h2⟩]
    exact ⟨h1, h0', h2, h3, rfl, h4, h5⟩
  · unfold pteOfA; rw [if_neg h0, if_neg (fun h => absurd h.1 (lt_irrefl 3))]
    exact ⟨by omega, le_refl 3, h0', iff_of_true h2 rfl, rfl, rfl, h3, rfl, attrsA_rel w⟩

/-- A table entry of `pteOfA` is a table descriptor above the last level. -/
theorem pteOfA_tab {k : Nat} {w : U64} {ppn : Fl4SpecA64.Ppn} (h : pteOfA k w = .pageTablePTE ppn) :
    dBitA w 0 = true ∧ k < 3 ∧ dBitA w 1 = true ∧ ppn = ppnA w := by
  unfold pteOfA at h
  by_cases h0 : dBitA w 0 = false
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  by_cases h1 : k < 3 ∧ dBitA w 1 = true
  · rw [if_pos h1] at h; cases h; exact ⟨by simpa using h0, h1.1, h1.2, rfl⟩
  · rw [if_neg h1] at h; cases h

theorem dBitA_bwv {n : Nat} (h : n < 2 ^ 64) (k : Nat) : dBitA (bwv n) k = decide (n / 2 ^ k % 2 = 1) := by
  rw [dBitA_eq, bwv_val h]

theorem dAddrA_mask (w : U64) : dAddrA w = w &&& vspace.ADDR_MASK := by unfold dAddrA vspace.ADDR_MASK; rfl

theorem dBitA_zero (k : Nat) : dBitA 0#u64 k = false := by
  unfold dBitA; simp

/-- A table entry of `w1` (`tabE t`, A64-Boot gen 9's `w1_tabE_addr`): a table descriptor naming `t`. -/
theorem tabE_okA {t : Nat} (ht : t = L1b ∨ t = L2b ∨ t = L3b) :
    dBitA (bwv (tabE t)) 0 = true ∧ dBitA (bwv (tabE t)) 1 = true ∧ (dAddrA (bwv (tabE t))).val < 2 ^ 44 ∧
      dTabA (bwv (tabE t)) = bwv t := by
  have ha := w1_tabE_addr t ht
  rw [← dAddrA_mask] at ha
  have hb : tabE t < 2 ^ 64 := by unfold tabE; rcases ht with rfl | rfl | rfl <;> norm_num
  refine ⟨?_, ?_, by rw [ha.1]; exact ha.2, ?_⟩
  · rw [dBitA_bwv hb]; unfold tabE; rcases ht with rfl | rfl | rfl <;> decide
  · rw [dBitA_bwv hb]; unfold tabE; rcases ht with rfl | rfl | rfl <;> decide
  · apply UScalar.eq_of_val_eq
    unfold dTabA
    have e : (18446603336221196288#u64 : U64).val = 18446603336221196288 := rfl
    rw [wa_valP, ha.1, e, bwv_val (by rcases ht with rfl | rfl | rfl <;> norm_num)]
    rcases ht with rfl | rfl | rfl <;> norm_num

/-- A page entry of `w1`'s level-3 table (`pgE f` for a page in the window): a page descriptor. -/
theorem pgE_okA {f : Nat} (h1 : PPb ≤ f) (h2 : f < PPb + 2 ^ 44) (h3 : f % 4096 = 0) :
    dBitA (bwv (pgE f)) 0 = true ∧ dBitA (bwv (pgE f)) 1 = true := by
  have hb : pgE f < 2 ^ 64 := by unfold pgE; omega
  rw [dBitA_bwv hb, dBitA_bwv hb]
  simp only [decide_eq_true_eq, pow_zero, pow_one, Nat.div_one]
  unfold pgE
  omega

/-! ## The root task's spec objects -/

/-- **The words of `w1`'s four tables** (module docstring), by the table's address and the byte offset. -/
def ptWA (q o : Nat) : U64 :=
  if q = VSb then (if o = 0 then bwv (tabE L1b) else 0#u64)
  else if q = L1b then (if o = 0 then bwv (tabE L2b) else 0#u64)
  else if q = L2b then (if o = 16 then bwv (tabE L3b) else 0#u64)
  else l3W o

theorem ptWA_VS (o : Nat) : ptWA VSb o = if o = 0 then bwv (tabE L1b) else 0#u64 := by
  unfold ptWA; rw [if_pos rfl]
theorem ptWA_L1 (o : Nat) : ptWA L1b o = if o = 0 then bwv (tabE L2b) else 0#u64 := by
  unfold ptWA; rw [if_neg (show L1b ≠ VSb by norm_num), if_pos rfl]
theorem ptWA_L2 (o : Nat) : ptWA L2b o = if o = 16 then bwv (tabE L3b) else 0#u64 := by
  unfold ptWA; rw [if_neg (show L2b ≠ VSb by norm_num), if_neg (show L2b ≠ L1b by norm_num), if_pos rfl]
theorem ptWA_L3 (o : Nat) : ptWA L3b o = l3W o := by
  unfold ptWA
  rw [if_neg (show L3b ≠ VSb by norm_num), if_neg (show L3b ≠ L1b by norm_num), if_neg (show L3b ≠ L2b by norm_num)]

/-- **A `w1` table as l4v's `pt`** (module docstring): the VSpace root a `VSRootPT`, the others `NormalPT`s. -/
def ptOfA (p : U64) : Fl4SpecA64.PT :=
  if p.val = VSb then .vsRootPT fun j => pteOfA 0 (ptWA p.val (8 * j.toNat))
  else .normalPT fun j => pteOfA (w1Lv p) (ptWA p.val (8 * j.toNat))

/-- **The root ASID pool** (`init_asid_pool`: entry `IT_ASID & 511 = 1` the VSpace root). -/
def w1PoolA : Fl4SpecA64.AsidPool := fun lo => if lo = 1 then some (.asidPoolVSpace (specPtr (bwv VSb))) else none

/-- **The root TCB's registers** (A64-Boot's `rtW`: `x0` the BootInfo address, `ELR` / `FaultIP` the entry point,
`SPSR = 0x140`, the others 0). -/
def rootRegsA : Fl4SpecA64.Register → Fl4SpecA64.Word
  | .x0 => 4202496 | .nextIP => 4194304 | .faultIP => 4194304 | .spsrEl1 => 0x140 | _ => 0

/-- **The root TCB** (module docstring; A64-Boot's `rtW`: `init_root_thread`). -/
def rootTcbA : Fl4SpecA64.Tcb :=
  { Fl4SpecA64.defaultTcb 0 with
    tcbArch := { (Fl4SpecA64.defaultTcb 0).tcbArch with
      tcbContext := { (Fl4SpecA64.defaultTcb 0).tcbArch.tcbContext with userRegs := rootRegsA } }
    tcbCtable := absCapA (rtCapA 0)
    tcbVtable := absCapA (rtCapA 1)
    tcbIpcframe := absCapA (rtCapA 2)
    tcbState := .running
    tcbIpcBuffer := BitVec.ofNat 64 4198400
    tcbMcpriority := 255#8
    tcbSchedContext := some (specPtr (bwv SCb))
    tcbPriority := 255#8 }

/-- **The root SC** (module docstring; A64-Boot's `rscW`: `configure_sched_context` with the time slice `sl`). -/
def rootScA (now sl : U64) : Fl4SpecA64.SchedContext :=
  { Fl4SpecA64.defaultSchedContext with
    scTcb := some (specPtr (bwv RTb))
    scRefills := [⟨now.bv, sl.bv⟩, ⟨now.bv, 0⟩]
    scRefillMax := 2 }

open Classical in
/-- **The heap at `w1`** (module docstring): `w0`'s heap with the root task's objects. -/
def w1KA (kb ib : U64) (nc : Nat) (now mt sl : U64) : Fl4SpecA64.KHeap := fun p =>
  if (fl4Ptr p).val = RRb then some (.cnode 13 (rootCsA nc))
  else if (fl4Ptr p).val = RTb then some (.tcb rootTcbA)
  else if (fl4Ptr p).val = SCb then some (.schedContext (rootScA now sl) 0)
  else if (fl4Ptr p).val = PLb then some (.archObj (.asidPool w1PoolA))
  else if fl4Ptr p ∈ w1Tb then some (.archObj (.pageTable (ptOfA (fl4Ptr p))))
  else if FrPg (fl4Ptr p).val then some (.archObj (.dataPage false .armSmallPage))
  else bootKA kb ib nc now mt p

/-- ASID-table entry 0 is the root pool (`init_asid_pool`). -/
def w1AsidA (hi : Fl4SpecA64.AsidHighIndex) : Option Fl4SpecA64.ObjRef :=
  if hi = 0 then some (specPtr (bwv PLb)) else none

/-- **The abstract state at `w1`** (module docstring). -/
def w1SA (kb ib : U64) (nc : Nat) (now mt sl : U64) : Fl4SpecA64.State Unit :=
  { bootSA kb ib nc now mt with
    kheap := w1KA kb ib nc now mt sl
    isOriginalCap := w1OrigA nc
    cdt := w1CdtA
    schedulerAction := .switchThread (specPtr (bwv RTb))
    interruptStates := fun irq => irqStOfA (irqW irq.toNat)
    archState := { (bootSA kb ib nc now mt).archState with armAsidTable := w1AsidA } }

/-- **The multi-core state at `w1`**: `bootMA` with the root TCB on core 0. -/
def w1MA (ib : U64) (nc : Nat) : Fl4SpecA64.McState :=
  { bootMA ib nc with
    tcbAffinity := fun p => if p = specPtr (bwv RTb) then some 0 else (bootMA ib nc).tcbAffinity p }

/-- **The ghosts at `w1`** (module docstring). -/
def w1ZA (kb ib : U64) (nc : Nat) : XSetsA :=
  ⟨w1ThA kb ib nc, ⟨w1G nc, w1Par⟩, (w1H kb ib nc).tcbs, (w1H kb ib nc).scs, bootCs nc, ∅, ∅, ∅,
    fun c => specPtr (idleTA ib c), fun c => scRenA (w1MA ib nc) (idleSA ib c), bootHwA,
    fun _ _ => [], fun _ => [], w1Pp, w1Tb, w1Lv, ∅, fun _ => 0⟩

/-! ## The heap -/

section heap
variable {kb ib now mt sl : U64} {nc : Nat}

theorem w1KA_old {p : Fl4SpecA64.ObjRef} (h : (fl4Ptr p).val < RRb) : w1KA kb ib nc now mt sl p = bootKA kb ib nc now mt p := by
  unfold w1KA
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by rintro (e | e | e | e) <;> omega), if_neg (by unfold FrPg; omega)]

theorem w1KA_rr : w1KA kb ib nc now mt sl (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA nc)) := by
  unfold w1KA; rw [fl4Ptr_specPtr, vRR, if_pos rfl]

theorem w1KA_rt : w1KA kb ib nc now mt sl (specPtr (bwv RTb)) = some (.tcb rootTcbA) := by
  unfold w1KA; rw [fl4Ptr_specPtr, vRT, if_neg (by norm_num), if_pos rfl]

theorem w1KA_sc : w1KA kb ib nc now mt sl (specPtr (bwv SCb)) = some (.schedContext (rootScA now sl) 0) := by
  unfold w1KA; rw [fl4Ptr_specPtr, vSC, if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]

theorem w1KA_pl : w1KA kb ib nc now mt sl (specPtr (bwv PLb)) = some (.archObj (.asidPool w1PoolA)) := by
  unfold w1KA; rw [fl4Ptr_specPtr, vPL, if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]

theorem w1Tb_val {p : U64} (hp : p ∈ w1Tb) : p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := hp

theorem w1KA_pt {p : U64} (hp : p ∈ w1Tb) :
    w1KA kb ib nc now mt sl (specPtr p) = some (.archObj (.pageTable (ptOfA p))) := by
  have h := w1Tb_val hp
  unfold w1KA; rw [fl4Ptr_specPtr, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos hp]

/-- **What the `w1` heap holds** (module docstring): the root task's objects, or `w0`'s. -/
theorem w1KA_cases (hL : BootLayA ib nc) {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject}
    (h : w1KA kb ib nc now mt sl p = some ko) :
    ko = .cnode 13 (rootCsA nc) ∨ ko = .tcb rootTcbA ∨ ko = .schedContext (rootScA now sl) 0 ∨
      ko = .archObj (.asidPool w1PoolA) ∨ (fl4Ptr p ∈ w1Tb ∧ ko = .archObj (.pageTable (ptOfA (fl4Ptr p)))) ∨
      ko = .archObj (.dataPage false .armSmallPage) ∨
      (bootKA kb ib nc now mt p = some ko ∧ ((∃ c < nc, p = specPtr (idleTA ib c) ∧ ∃ sc, ko = .tcb (idleTcbA sc)) ∨
        (∃ t, ko = .schedContext (idleScObjA now mt t) 0) ∨ ko = .cnode 0 (Fl4SpecA64.emptyCnode 0))) := by
  unfold w1KA at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  · cases h; exact Or.inl rfl
  · cases h; exact Or.inr (Or.inl rfl)
  · cases h; exact Or.inr (Or.inr (Or.inl rfl))
  · cases h; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl⟩))))
  · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, bootKA_cases hL h⟩)))))

/-- An idle TCB of `w1` (`w0`'s). -/
theorem w1KA_idle (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) {c : Nat} (hc : c < nc) :
    w1KA kb ib nc now mt sl (specPtr (idleTA ib c)) = some (.tcb (idleTcbA (scRenA (bootMA ib nc) (idleSA ib c)))) := by
  have := P.ibR
  rw [w1KA_old (by rw [fl4Ptr_specPtr, idleTA_val' hL hc]; omega)]
  exact bootKA_tcb hL hc

end heap

/-! ## The root TCB's caps and the CSpace interface -/

theorem rootTcbA_slot {i : Nat} (hi : i < tcbSlotsA) :
    Fl4SpecA64.tcbCnodeMap rootTcbA (Fl4SpecA64.tcbCnodeIndex i) = some (absCapA (rtCapA i)) := by
  unfold tcbSlotsA at hi
  interval_cases i <;>
    simp [Fl4SpecA64.tcbCnodeMap, Function.update_apply, tcbIdx_eq, Fl4SpecA64.tcbStage2Slot,
      Fl4SpecA64.tcbHighVSpaceSlot, rootTcbA, Fl4SpecA64.defaultTcb, Fl4SpecA64.ExtTcb.default, rtCapA, absCapA]

section cs
variable {kb ib now mt sl : U64} {nc : Nat}

/-- **`W1CsA` at `w1SA`** (module docstring). -/
theorem w1SA_cs (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    W1CsA kb ib nc (w1SA kb ib nc now mt sl) where
  cn := w1KA_rr
  rt := ⟨rootTcbA, w1KA_rt, fun _ hi => rootTcbA_slot hi⟩
  idle c hc := ⟨_, w1KA_idle hL P hc, fun _ hi => idleTcbA_slot _ hi⟩
  irq q hq := by
    obtain ⟨i, hi, hv⟩ := irqN_val hK hq
    have := P.kbR
    show w1KA kb ib nc now mt sl (specPtr q) = _
    rw [w1KA_old (by rw [fl4Ptr_specPtr]; omega)]
    exact bootKA_irq hL hK hq
  cdt _ := rfl
  orig _ := rfl

end cs

/-! ## The tables -/

theorem lvVS {p : U64} (h : p.val = VSb) : w1Lv p = 0 := by unfold w1Lv; rw [h]; norm_num
theorem lvL1 {p : U64} (h : p.val = L1b) : w1Lv p = 1 := by unfold w1Lv; rw [h]; norm_num
theorem lvL2 {p : U64} (h : p.val = L2b) : w1Lv p = 2 := by unfold w1Lv; rw [h]; norm_num
theorem lvL3 {p : U64} (h : p.val = L3b) : w1Lv p = 3 := by unfold w1Lv; rw [h]; norm_num

/-- A table entry naming table `t` at depth `k` is `WordOkA`. -/
theorem tabE_wordOkA {t : Nat} (ht : t = L1b ∨ t = L2b ∨ t = L3b) {k : Nat} (hk : k < 3)
    (hl : w1Lv (bwv t) = k + 1) : WordOkA w1Tb w1Lv k (bwv (tabE t)) := by
  obtain ⟨b0, b1, ha, ht'⟩ := tabE_okA ht
  refine Or.inr (Or.inl ⟨hk, b1, ha, ?_, by rw [ht']; exact hl⟩)
  rw [ht']
  show (bwv t).val = VSb ∨ (bwv t).val = L1b ∨ (bwv t).val = L2b ∨ (bwv t).val = L3b
  rw [bwv_val (by rcases ht with rfl | rfl | rfl <;> norm_num)]
  omega

theorem zero_wordOkA {k : Nat} : WordOkA w1Tb w1Lv k 0#u64 := Or.inl (dBitA_zero 0)

/-- **Every word of `w1`'s four tables is `WordOkA`** (module docstring). -/
theorem ptWA_ok {p : U64} (hp : p ∈ w1Tb) (o : Nat) : WordOkA w1Tb w1Lv (w1Lv p) (ptWA p.val o) := by
  rcases w1Tb_val hp with h | h | h | h
  · rw [lvVS h, h, ptWA_VS]
    split_ifs
    · exact tabE_wordOkA (Or.inl rfl) (by omega) (lvL1 vL1)
    · exact zero_wordOkA
  · rw [lvL1 h, h, ptWA_L1]
    split_ifs
    · exact tabE_wordOkA (Or.inr (Or.inl rfl)) (by omega) (lvL2 vL2)
    · exact zero_wordOkA
  · rw [lvL2 h, h, ptWA_L2]
    split_ifs
    · exact tabE_wordOkA (Or.inr (Or.inr rfl)) (by omega) (lvL3 vL3)
    · exact zero_wordOkA
  · rw [lvL3 h, h, ptWA_L3]
    have ha : (dAddrA (l3W o)).val < 2 ^ 44 := by rw [dAddrA_mask]; exact w1_l3W_addr o
    have pg : ∀ f, PPb ≤ f → f < PPb + 2 ^ 44 → f % 4096 = 0 → l3W o = bwv (pgE f) → WordOkA w1Tb w1Lv 3 (l3W o) :=
      fun f h1 h2 h3 e => Or.inr (Or.inr ⟨rfl, by rw [e]; exact (pgE_okA h1 h2 h3).2, ha⟩)
    by_cases c0 : o = 0
    · exact pg IMb (by norm_num) (by norm_num) (by norm_num) (by unfold l3W; rw [if_pos c0])
    by_cases c8 : o = 8
    · exact pg IPb (by norm_num) (by norm_num) (by norm_num) (by unfold l3W; rw [if_neg c0, if_pos c8])
    by_cases c16 : o = 16
    · exact pg BIb (by norm_num) (by norm_num) (by norm_num) (by unfold l3W; rw [if_neg c0, if_neg c8, if_pos c16])
    by_cases cE : 24 ≤ o ∧ o < 280
    · exact pg (EFb + 4096 * ((o - 24) / 8)) (by omega) (by omega) (by omega)
        (by unfold l3W; rw [if_neg c0, if_neg c8, if_neg c16, if_pos cE])
    · have e : l3W o = 0#u64 := by unfold l3W; rw [if_neg c0, if_neg c8, if_neg c16, if_neg cE]
      rw [e]; exact zero_wordOkA

theorem ptOfA_type {p : U64} (hp : p ∈ w1Tb) : Fl4SpecA64.ptType (ptOfA p) = ptTyA (w1Lv p) := by
  unfold ptOfA
  by_cases h : p.val = VSb
  · rw [if_pos h, lvVS h]; rfl
  · rw [if_neg h]
    have : w1Lv p ≠ 0 := by rcases w1Tb_val hp with e | e | e | e <;> [exact absurd e h; rw [lvL1 e]; rw [lvL2 e];
      rw [lvL3 e]] <;> omega
    unfold ptTyA; rw [if_neg this]; rfl

/-- An entry of a `w1` table at any spec index is the decoding of one of its words. -/
theorem ptOfA_applyW (p : U64) (i : Fl4SpecA64.Word) :
    ∃ o < 4096, Fl4SpecA64.ptApply (ptOfA p) i = pteOfA (w1Lv p) (ptWA p.val o) := by
  unfold ptOfA
  by_cases h : p.val = VSb
  · rw [if_pos h, lvVS h]
    refine ⟨8 * (Fl4SpecA64.ucast Fl4SpecA64.vsIndexLen i).toNat, ?_, rfl⟩
    have : (Fl4SpecA64.ucast Fl4SpecA64.vsIndexLen i).toNat < 512 := (Fl4SpecA64.ucast Fl4SpecA64.vsIndexLen i).isLt
    omega
  · rw [if_neg h]
    refine ⟨8 * (Fl4SpecA64.ucast Fl4SpecA64.ptIndexLen i).toNat, ?_, rfl⟩
    have : (Fl4SpecA64.ucast Fl4SpecA64.ptIndexLen i).toNat < 512 := (Fl4SpecA64.ucast Fl4SpecA64.ptIndexLen i).isLt
    omega

/-- An entry of a `w1` table at an FL4 index `i < 512`. -/
theorem ptOfA_apply (p : U64) {i : U64} (hi : i.val < 512) :
    Fl4SpecA64.ptApply (ptOfA p) i.bv = pteOfA (w1Lv p) (ptWA p.val (8 * i.val)) := by
  have e : ∀ n, (Fl4SpecA64.ucast n i.bv).toNat = i.val % 2 ^ n := fun n => by
    rw [show Fl4SpecA64.ucast n i.bv = i.bv.setWidth n from rfl, BitVec.toNat_setWidth]; rfl
  unfold ptOfA
  by_cases h : p.val = VSb
  · rw [if_pos h, lvVS h]
    show pteOfA 0 (ptWA p.val (8 * (Fl4SpecA64.ucast Fl4SpecA64.vsIndexLen i.bv).toNat)) = _
    rw [e]; exact congrArg _ (congrArg _ (by rw [Nat.mod_eq_of_lt (by exact hi)]))
  · rw [if_neg h]
    show pteOfA _ (ptWA p.val (8 * (Fl4SpecA64.ucast Fl4SpecA64.ptIndexLen i.bv).toNat)) = _
    rw [e]; exact congrArg _ (congrArg _ (by rw [Nat.mod_eq_of_lt (by exact hi)]))

/-! ## FL4's VSpace words at `w1` -/

section mem
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

theorem rootW_l3 {o : Nat} (ho : o < 4096) (b : U64) : rootW ib nc now sl uw (421888 + o) b = l3W o := by
  unfold rootW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 421888 + o - 421888 = o by omega]

/-- **The ASID table at `w1`**: entry 0 the pool, the rest zero. -/
theorem w1_asidW {hi : U64} (hh : hi.val < 128) :
    w1M kb ib nc r now mt sl uw (atAF kb hi) = if hi.val = 0 then bwv PLb else 0#u64 := by
  have hk := P.w0.kbw
  have hv := atAF_valA (kb := kb) hk hh
  by_cases h0 : hi.val = 0
  · rw [if_pos h0, w1M_ks P (o := 772352) (by omega) (by omega)]
    unfold ksW1; rw [if_neg (by omega), if_pos rfl]
  · rw [if_neg h0, w1M_ksOld P (o := 772352 + 8 * hi.val) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact boot_asidW P.w0 hh

/-- **The pool's words at `w1`**: entry 1 the VSpace root, the rest zero. -/
theorem w1_poolW {lo : U64} (hl : lo.val < 512) :
    w1M kb ib nc r now mt sl uw (peAF (bwv PLb) lo) = if lo.val = 1 then bwv VSb else 0#u64 := by
  have hv := peAF_valA (p := bwv PLb) (by rw [vPL]; norm_num) hl
  rw [vPL] at hv
  rw [w1M_root P (o := 397312 + 8 * lo.val) (by omega) (by omega), rootW_pl (by omega)]
  by_cases h : lo.val = 1
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

/-- **A table's words at `w1`** are `ptWA`'s. -/
theorem w1_ptMem {p : U64} (hp : p ∈ w1Tb) {i : U64} (hi : i.val < 512) :
    w1M kb ib nc r now mt sl uw (peAF p i) = ptWA p.val (8 * i.val) := by
  have hb := w1Tb_val hp
  have hv := peAF_valA (p := p) (by omega) hi
  rcases hb with h | h | h | h
  · rw [w1M_root P (o := 393216 + 8 * i.val) (by omega) (by omega), rootW_vs (by omega)]
    rw [h, ptWA_VS]
  · rw [w1M_root P (o := 413696 + 8 * i.val) (by omega) (by omega), rootW_l1 (by omega)]
    rw [h, ptWA_L1]
  · rw [w1M_root P (o := 417792 + 8 * i.val) (by omega) (by omega), rootW_l2 (by omega)]
    rw [h, ptWA_L2]
  · rw [w1M_root P (o := 421888 + 8 * i.val) (by omega) (by omega), rootW_l3 P (by omega)]
    rw [h, ptWA_L3]

end mem

/-! ## The VSpace relation, the spec invariant and the hardware-root tie at `w1` -/

section vs
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

theorem bwv_PL_ne0 : bwv PLb ≠ 0#u64 := fun e => by have := congrArg UScalar.val e; rw [vPL] at this; simp at this

theorem ofNat7_ne0 {hi : U64} (hh : hi.val < 128) (h0 : hi.val ≠ 0) : BitVec.ofNat 7 hi.val ≠ 0 := by
  intro e
  have h := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  exact h0 h

theorem ofNat9_eq1 {lo : U64} (hl : lo.val < 512) : BitVec.ofNat 9 lo.val = 1 ↔ lo.val = 1 := by
  constructor
  · intro e
    have h := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    exact h
  · intro h; rw [h]; rfl

/-- **`VsRelA` at `w1`** (module docstring). -/
theorem w1_vsRelA (P : BootLay1 kb ib nc) :
    VsRelA w1Pp w1Tb w1Lv ∅ ∅ (w1M kb ib nc r now mt sl uw) kb (w1SA kb ib nc now mt sl) where
  table hi hh := by
    show w1AsidA (BitVec.ofNat 7 hi.val) = optPtrA (w1M kb ib nc r now mt sl uw (atAF kb hi))
    rw [w1_asidW P hh]
    unfold w1AsidA
    by_cases h0 : hi.val = 0
    · rw [if_pos h0, h0, if_pos (by decide)]
      unfold optPtrA; rw [if_neg bwv_PL_ne0]
    · rw [if_neg h0, if_neg (ofNat7_ne0 hh h0), optPtrA_zero]
  tmem hi hh h := by
    rw [w1_asidW P hh] at h ⊢
    by_cases h0 : hi.val = 0
    · rw [if_pos h0]; exact vPL
    · rw [if_neg h0] at h; exact absurd rfl h
  pool p hp := by
    obtain rfl : p = bwv PLb := UScalar.eq_of_val_eq (by rw [vPL]; exact hp)
    refine ⟨w1PoolA, w1KA_pl, fun _ lo hl => ?_⟩
    rw [w1_poolW P hl]
    unfold w1PoolA
    by_cases h : lo.val = 1
    · rw [if_pos ((ofNat9_eq1 hl).2 h), if_pos h]
      unfold poolEntA; rw [if_neg (fun e => by have := congrArg UScalar.val e; rw [vVS] at this; simp at this)]
      rfl
    · rw [if_neg (fun e => h ((ofNat9_eq1 hl).1 e)), if_neg h, poolEntA_zero]
  kind p hp _ lo hl := by
    obtain rfl : p = bwv PLb := UScalar.eq_of_val_eq (by rw [vPL]; exact hp)
    rw [w1_poolW P hl]
    by_cases h : lo.val = 1
    · rw [if_pos h]
      have u : untagA (bwv VSb) = bwv VSb := by unfold untagA; rfl
      refine Or.inr (Or.inl ⟨by simp [tagA, vVS], ?_, ?_⟩) <;> rw [u]
      · exact Or.inl vVS
      · exact lv_vs
    · rw [if_neg h]; exact Or.inl rfl
  asid0 _ := by
    rw [w1_asidW P (hi := 0#u64) (by decide), if_pos (show (0#u64 : U64).val = 0 from rfl),
      w1_poolW P (lo := 0#u64) (by decide), if_neg (show ¬ (0#u64 : U64).val = 1 by decide)]
  pt p hp := by
    refine ⟨ptOfA p, w1KA_pt hp, ptOfA_type hp, fun _ i hi => ?_⟩
    rw [w1_ptMem P hp hi, ptOfA_apply p hi]
    exact pteOfA_rel (ptWA_ok hp _)
  high _ hy := absurd hy (Set.notMem_empty _)
  lv p hp := by rcases w1Tb_val hp with e | e | e | e <;> [rw [lvVS e]; rw [lvL1 e]; rw [lvL2 e]; rw [lvL3 e]] <;> omega
  al p hp := Nat.dvd_of_mod_eq_zero (by rcases w1Tb_val hp with e | e | e | e <;> omega)
  pal p hp := Nat.dvd_of_mod_eq_zero (by have e : p.val = PLb := hp; omega)
  yal _ hy := absurd hy (Set.notMem_empty _)
  ytb _ hy := absurd hy (Set.notMem_empty _)

theorem w1AsidA_some {hi : Fl4SpecA64.AsidHighIndex} {p : Fl4SpecA64.ObjRef} (h : w1AsidA hi = some p) :
    hi = 0 ∧ p = specPtr (bwv PLb) := by
  unfold w1AsidA at h
  split_ifs at h with e
  · cases h; exact ⟨e, rfl⟩

/-- **`SpecVsA` at `w1SA`** (module docstring). -/
theorem w1_specVsA (hL : BootLayA ib nc) : SpecVsA (w1SA kb ib nc now mt sl) where
  tab hi p h := by
    obtain ⟨-, rfl⟩ := w1AsidA_some (show w1AsidA hi = some p from h)
    exact ⟨_, w1KA_pl⟩
  tabInj hi hi' p h h' := by
    rw [(w1AsidA_some (show w1AsidA hi = some p from h)).1, (w1AsidA_some (show w1AsidA hi' = some p from h')).1]
  asid0 p f h hk := by
    obtain ⟨-, rfl⟩ := w1AsidA_some (show w1AsidA 0 = some p from h)
    change w1KA kb ib nc now mt sl _ = _ at hk
    rw [w1KA_pl] at hk
    cases hk
    unfold w1PoolA; rw [if_neg (by decide)]
  pool p f lo e hk he := by
    change w1KA kb ib nc now mt sl _ = _ at hk
    rcases w1KA_cases hL hk with e1 | e1 | e1 | e1 | ⟨-, e1⟩ | e1 | ⟨-, ⟨_, _, _, _, e1⟩ | ⟨_, e1⟩ | e1⟩ <;> cases e1
    unfold w1PoolA at he
    split_ifs at he
    cases he
    exact Or.inl ⟨ptOfA (bwv VSb), w1KA_pt (Or.inl vVS), by unfold ptOfA; rw [if_pos vVS]; rfl⟩
  pte p t i ppn hk he := by
    change w1KA kb ib nc now mt sl _ = _ at hk
    rcases w1KA_cases hL hk with e1 | e1 | e1 | e1 | ⟨hq, e1⟩ | e1 | ⟨-, ⟨_, _, _, _, e1⟩ | ⟨_, e1⟩ | e1⟩ <;> cases e1
    obtain ⟨o, -, ho⟩ := ptOfA_applyW (fl4Ptr p) i
    rw [ho] at he
    obtain ⟨b0, hk3, -, rfl⟩ := pteOfA_tab he
    rcases ptWA_ok hq o with h | ⟨-, -, ha, hT, hLv⟩ | ⟨e3, -⟩
    · rw [h] at b0; cases b0
    · rw [paddrFromPpn_ppnA _ ha, ptrFromPAddr_wa, pptrBase_litA]
      show ∃ t', w1KA kb ib nc now mt sl (specPtr (dTabA _)) = _ ∧ _
      refine ⟨_, w1KA_pt hT, ?_⟩
      rw [ptOfA_type hT, hLv]; rfl
    · omega
  hpte p l1 i ppn hk he := by
    change w1KA kb ib nc now mt sl _ = _ at hk
    rcases w1KA_cases hL hk with e1 | e1 | e1 | e1 | ⟨-, e1⟩ | e1 | ⟨-, ⟨_, _, _, _, e1⟩ | ⟨_, e1⟩ | e1⟩ <;> cases e1

/-- **The hardware-root tie at `w1`** (module docstring): the current thread is core 0's idle thread. -/
theorem w1_hwTieA (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) (s2 : Option HwRootA) :
    HwTieA (w1ZA kb ib nc) s2 (w1SA kb ib nc now mt sl) := by
  have ht : (w1SA kb ib nc now mt sl).kheap (specPtr (idleTA ib 0)) = _ := w1KA_idle hL P hL.nc0
  refine ⟨?_, HwS2TieA.of_none ((vcpuOfA_of ht).trans (idleTcbA_vcpu _))⟩
  unfold HwS1TieA
  show bootHwA = vmRootA (w1SA kb ib nc now mt sl) (specPtr (idleTA ib 0))
  exact (vmRootA_global (σ := w1SA kb ib nc now mt sl) (t := specPtr (idleTA ib 0))
    (fun pt asid v => by rw [vtCapA_of ht, idleTcbA_slot _ (by decide)]; exact fun e => by cases e)).symm

end vs

end

end Fl4ProofsA64.P3
