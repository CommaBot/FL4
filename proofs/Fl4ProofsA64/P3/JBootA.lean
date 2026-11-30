/-
P3 (aarch64, A64-P3 S3 gen 1): **the early non-vacuity witness `jbootA`**: `JAtZAX` (the joint relation with its
three extension records) and `SInvXA` hold **jointly**, at `nc` cores (`0 < nc ≤ 128`), at the pair

* implementation: any `LawfulStore` state `s` whose words are A64-Boot's `w0` (`BootWordsA`, below), and
* abstract: **`bootSA ib nc now`**, l4v's `init_A_st` (`Fl4SpecA64.initASt`) with the heap laid out as FL4's boot
  (`bootKA`: core `c`'s idle TCB at `ib + 8192 c`, its idle SC at `+ 4096`; core 0's idle SC named
  `idle_sc_ptr`, `scRenA`), with `m = bootMA ib nc` (core 0's view, each core's idle thread and SC, each idle TCB's
  affinity its core).

So the relation is not vacuous at FL4's boot layout **with any number of cores**, unlike x86's (jboot gen 6:
`idle2_not_sinvX`, two idle TCBs against x86's `OnlyIdle`). `initASt` itself is not used as the abstract state for
the reason x86 found (JBootInitA `initASt_not_jAtZ`: l4v's fixed `idle_thread_ptr` is not FL4's idle TCB); `bootSA`
keeps every other field of `initASt`.

**Not visible from this branch**: A64-Boot's `w0` (`par/a64-boot`, `P1/BootWit.lean`: `bootS kb ib nc r now mt` over
the store `bst` / `bL`) is not an ancestor of `par/a64-p3s3` (`a17703031`), so the witness is stated against a
parameterised state. **To plug `w0` in** (after both branches meet): prove `BootWordsA bst (bootS kb ib nc r now mt)
ib now nc` from `bootM`'s word lemmas (every field is a word `create_idle_threads` / `create_idle_thread` /
`init_core_state` writes, or a zero of the cleared block / idle area: BootWit's docstring list), and `BootLayA ib nc`
from `BootLay kb ib nc` (`ib4k`, `ib0`, `nc0`, `nc128`, `ibw`; `scOff` at the concrete `ib = 2^31`); `BootLayA`'s
satisfiability is `bootLayA_ex` (A64-Boot's `boot_witness` constants). `w1` (post-`create_root_task`) needs the
CNode, untyped and VSpace rows of S4 and is not attempted.

Named premises of `jbootA`:
* `hW : BootWordsA st s ib now nc` **[J]** — the boot state's words (discharged by A64-Boot's `w0`, above);
* `hL : BootLayA ib nc` **[J]** — the idle area's layout (A64-Boot's `BootLay`, plus `scOff`);
* `hAR : AR a (bootSA ib nc now).archState` **[P]** — the platform's arch state at boot is related to l4v's
  `init_arch_state` (the arch relation is a parameter of `XTopAtA`).

Not covered (S4): the IRQ node (`bootSA` has no IRQ CNodes; no IRQ relation yet), the global page table, the root
task (`w1`).
-/
import Fl4ProofsA64.P3.JointA
import Fl4ProofsA64.P3.SInvXA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The boot layout -/

/-- Core `c`'s idle TCB (`idle_base + 8192 c`, A64-Boot's IdleArea). -/
def idleTA (ib : U64) (c : Nat) : U64 := ⟨ib.bv + BitVec.ofNat 64 (8192 * c)⟩

/-- Core `c`'s idle SC (`idle_base + 8192 c + 4096`). -/
def idleSA (ib : U64) (c : Nat) : U64 := ⟨ib.bv + BitVec.ofNat 64 (8192 * c + 4096)⟩

/-- `idle_sc_ptr` as a number (`pptr_base + 0x3000`, `pptr_base = 2^39`). -/
theorem idleScPtr_toNat : Fl4SpecA64.idleScPtr.toNat = 549755826176 := by decide

/-- **The idle area's layout** [J] (A64-Boot's `BootLay` for the idle area, and `scOff`: the area misses l4v's
`idle_sc_ptr`). -/
structure BootLayA (ib : U64) (nc : Nat) : Prop where
  al : ib.val % 4096 = 0
  pos : 0 < ib.val
  nc0 : 0 < nc
  nc128 : nc ≤ 128
  fit : ib.val + nc * 8192 ≤ 2 ^ 64
  scOff : 549755826176 < ib.val ∨ ib.val + nc * 8192 ≤ 549755826176

/-- `BootLayA` at A64-Boot's `boot_witness` constants (`ib = 2^31`, 128 cores). -/
theorem bootLayA_ex : BootLayA 2147483648#u64 128 := ⟨by decide, by decide, by decide, by decide, by decide,
  Or.inr (by decide)⟩

section lay
variable {ib : U64} {nc : Nat} (hL : BootLayA ib nc)
include hL

theorem idleTA_val {c : Nat} (hc : c < nc) : (idleTA ib c).val = ib.val + 8192 * c := by
  have hf := hL.fit
  show (ib.bv + BitVec.ofNat 64 (8192 * c)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : ib.bv.toNat = ib.val := rfl
  omega

theorem idleSA_val {c : Nat} (hc : c < nc) : (idleSA ib c).val = ib.val + 8192 * c + 4096 := by
  have hf := hL.fit
  show (ib.bv + BitVec.ofNat 64 (8192 * c + 4096)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : ib.bv.toNat = ib.val := rfl
  omega

theorem idleTA_inj {c d : Nat} (hc : c < nc) (hd : d < nc) (h : (idleTA ib c).bv = (idleTA ib d).bv) : c = d := by
  have e := congrArg BitVec.toNat h
  have h1 := idleTA_val hL hc
  have h2 := idleTA_val hL hd
  have : (idleTA ib c).val = (idleTA ib d).val := e
  omega

theorem idleSA_inj {c d : Nat} (hc : c < nc) (hd : d < nc) (h : (idleSA ib c).bv = (idleSA ib d).bv) : c = d := by
  have e := congrArg BitVec.toNat h
  have h1 := idleSA_val hL hc
  have h2 := idleSA_val hL hd
  have : (idleSA ib c).val = (idleSA ib d).val := e
  omega

theorem idleSA_ne_TA {c d : Nat} (hc : c < nc) (hd : d < nc) : (idleSA ib c).bv ≠ (idleTA ib d).bv := by
  intro h
  have e := congrArg BitVec.toNat h
  have h1 := idleSA_val hL hc
  have h2 := idleTA_val hL hd
  have : (idleSA ib c).val = (idleTA ib d).val := e
  omega

theorem idleTA_ne_sc {c : Nat} (hc : c < nc) : (idleTA ib c).bv ≠ Fl4SpecA64.idleScPtr := by
  intro h
  have e := congrArg BitVec.toNat h
  rw [idleScPtr_toNat] at e
  have h1 := idleTA_val hL hc
  have : (idleTA ib c).val = 549755826176 := e
  have := hL.scOff
  omega

theorem idleSA_ne_sc {c : Nat} (hc : c < nc) : (idleSA ib c).bv ≠ Fl4SpecA64.idleScPtr := by
  intro h
  have e := congrArg BitVec.toNat h
  rw [idleScPtr_toNat] at e
  have h1 := idleSA_val hL hc
  have : (idleSA ib c).val = 549755826176 := e
  have := hL.scOff
  omega

theorem idleTA_ne0 {c : Nat} (hc : c < nc) : idleTA ib c ≠ 0#u64 := by
  intro h
  have h1 := congrArg UScalar.val h
  rw [idleTA_val hL hc] at h1
  have h2 := hL.pos
  have h3 : (0#u64 : U64).val = 0 := rfl
  omega

theorem idleSA_ne0 {c : Nat} (hc : c < nc) : idleSA ib c ≠ 0#u64 := by
  intro h
  have h1 := congrArg UScalar.val h
  rw [idleSA_val hL hc] at h1
  have h3 : (0#u64 : U64).val = 0 := rfl
  omega

end lay

/-- `TA + 4096` is `SA` (modular, no premise). -/
theorem idleTA_add (ib : U64) (c : Nat) : (⟨(idleTA ib c).bv + 4096#64⟩ : U64) = idleSA ib c := by
  apply UScalar.eq_of_val_eq
  show ((ib.bv + BitVec.ofNat 64 (8192 * c)) + 4096#64).toNat = (ib.bv + BitVec.ofNat 64 (8192 * c + 4096)).toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `SA - 4096` is `TA` (modular, no premise). -/
theorem idleSA_sub (ib : U64) (c : Nat) : (idleSA ib c).bv - 4096#64 = (idleTA ib c).bv := by
  apply BitVec.eq_of_toNat_eq
  show (ib.bv + BitVec.ofNat 64 (8192 * c + 4096) - 4096#64).toNat = (ib.bv + BitVec.ofNat 64 (8192 * c)).toNat
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## The boot ghosts and abstract state -/

/-- The idle TCBs. -/
def bootTA (ib : U64) (nc : Nat) : Set U64 := {t | ∃ c < nc, t = idleTA ib c}

/-- The idle SCs. -/
def bootCA (ib : U64) (nc : Nat) : Set U64 := {x | ∃ c < nc, x = idleSA ib c}

/-- The typed heap at boot: the idle TCBs. -/
def bootThA (ib : U64) (nc : Nat) : TypedHeapA := fun p => if p ∈ bootTA ib nc then some .tcb else none

/-- The ghost sets at boot (no CNode, no CDT edge, no VCPU, no FL4 root). -/
def bootZA (ib : U64) (nc : Nat) : XSetsA :=
  ⟨bootThA ib nc, ⟨[], fun _ => none⟩, bootTA ib nc, bootCA ib nc, {c | c.val < nc}, ∅, ∅, ∅⟩

/-- The multi-core state at boot, core 0's view. -/
def bootMA (ib : U64) (nc : Nat) : Fl4SpecA64.McState where
  curCore := 0
  idleThreadOf c := (idleTA ib c).bv
  idleScOf c := (idleSA ib c).bv
  tcbAffinity p := if h : ∃ c, c < nc ∧ p = (idleTA ib c).bv then some (Classical.choose h) else none

/-- An idle TCB: l4v's `init_kheap` idle TCB (`default_tcb` in `IdleThreadState`) with its SC. -/
def idleTcbA (sc : Fl4SpecA64.ObjRef) : Fl4SpecA64.Tcb :=
  { Fl4SpecA64.defaultTcb 0 with tcbState := .idleThreadState, tcbSchedContext := some sc }

/-- An idle SC bound to `t` (one refill). -/
def idleScObjA (t : Fl4SpecA64.ObjRef) : Fl4SpecA64.SchedContext :=
  { Fl4SpecA64.defaultSchedContext with scTcb := some t, scRefills := [⟨0, 0⟩] }

/-- **The boot heap** (module docstring). -/
def bootKA (ib : U64) (nc : Nat) : Fl4SpecA64.KHeap := fun p =>
  if p = Fl4SpecA64.idleScPtr then some (.schedContext (idleScObjA (idleTA ib 0).bv) 0)
  else if ∃ c, c < nc ∧ p = (idleTA ib c).bv then some (.tcb (idleTcbA (scRenA (bootMA ib nc) ⟨p + 4096#64⟩)))
  else if ∃ c, 0 < c ∧ c < nc ∧ p = (idleSA ib c).bv then some (.schedContext (idleScObjA (p - 4096#64)) 0)
  else none

/-- **The abstract boot state** (module docstring): `initASt` with FL4's boot heap and idle thread. -/
def bootSA (ib : U64) (nc : Nat) (now : U64) : Fl4SpecA64.State Unit :=
  { Fl4SpecA64.initASt (Z := Unit) with
    kheap := bootKA ib nc,
    isOriginalCap := fun _ => false,
    curThread := (idleTA ib 0).bv,
    idleThread := (idleTA ib 0).bv,
    curTime := now.bv }

/-- The boot state's heap is `bootKA`. -/
theorem bootSA_kheap (ib : U64) (nc : Nat) (now : U64) : (bootSA ib nc now).kheap = bootKA ib nc := rfl

theorem idleScObjA_tcb (t : Fl4SpecA64.ObjRef) : (idleScObjA t).scTcb = some t := rfl

/-! ## The boot words -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The words of the boot state the relation reads** [J] (module docstring: A64-Boot's `w0` writes each). -/
structure BootWordsA (st : machine.Store S) [L : LawfulStore st] (s : S) (ib now : U64) (nc : Nat) : Prop where
  cpu : L.cpu s = 0#u64
  ksFit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64
  ksApart : ib.val + nc * 8192 ≤ (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ ib.val
  idleT : ∀ c : U64, c.val < nc → L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) = idleTA ib c.val
  idleS : ∀ c : U64, c.val < nc → L.mem s (L.nodeAt s c layout.node.IDLE_SC) = idleSA ib c.val
  curT : ∀ c : U64, c.val < nc → L.mem s (L.nodeAt s c layout.node.CUR_THREAD) = idleTA ib c.val
  curS : ∀ c : U64, c.val < nc → L.mem s (L.nodeAt s c layout.node.CUR_SC) = idleSA ib c.val
  act : L.mem s (L.nodeAt s 0#u64 layout.node.SCHED_ACTION) = 0#u64
  time : L.mem s (L.nodeAt s 0#u64 layout.node.CUR_TIME) = now
  tst : ∀ c < nc, L.mem s (stA (idleTA ib c)) = 7#u64
  aff : ∀ c < nc, (L.mem s (affA (idleTA ib c))).val = c
  tsc : ∀ c < nc, L.mem s (scA (idleTA ib c)) = idleSA ib c
  vcpu : ∀ c < nc, L.mem s (wa (idleTA ib c) 3664#u64) = 0#u64
  runV : ∀ c < nc, L.mem s (runVcpuA (idleTA ib c)) = 0#u64
  null : ∀ c < nc, ∀ i < tcbSlotsA, capAtA (L.mem s) (slotAddrA (idleTA ib c).bv (BitVec.ofNat 64 i)) = .Null
  rev : ∀ c < nc, ∀ i < tcbSlotsA, revA (L.mem s) (slotAddrA (idleTA ib c).bv (BitVec.ofNat 64 i)) = false
  scTcb : ∀ c < nc, L.mem s (wa (idleSA ib c) 24#u64) = idleTA ib c

end

/-! ## Facts of the boot state -/

/-- The TCB slot indices are distinct (seven of FL4's, in a 3-bit index). -/
theorem tcbIdx_inj : ∀ i < 8, ∀ j < 8, Fl4SpecA64.tcbCnodeIndex i = Fl4SpecA64.tcbCnodeIndex j → i = j := by
  decide

theorem tcbIdx_eq {i j : Nat} (hi : i < 8) (hj : j < 8) :
    Fl4SpecA64.tcbCnodeIndex i = Fl4SpecA64.tcbCnodeIndex j ↔ i = j :=
  ⟨tcbIdx_inj i hi j hj, fun h => h ▸ rfl⟩

/-- A TCB slot index read back as a slot number. -/
theorem ofBl_tcbIdx : ∀ i < 8, (Fl4SpecA64.ofBl (Fl4SpecA64.tcbCnodeIndex i) : BitVec 64) = BitVec.ofNat 64 i := by
  decide

/-- Every one of an idle TCB's seven slots is a null cap. -/
theorem idleTcbA_slot (sc : Fl4SpecA64.ObjRef) {i : Nat} (hi : i < tcbSlotsA) :
    Fl4SpecA64.tcbCnodeMap (idleTcbA sc) (Fl4SpecA64.tcbCnodeIndex i) = some .nullCap := by
  unfold tcbSlotsA at hi
  interval_cases i <;>
    simp [Fl4SpecA64.tcbCnodeMap, Function.update_apply, tcbIdx_eq, Fl4SpecA64.tcbStage2Slot,
      Fl4SpecA64.tcbHighVSpaceSlot, idleTcbA, Fl4SpecA64.defaultTcb, Fl4SpecA64.ExtTcb.default]

section heap
variable {ib : U64} {nc : Nat} (hL : BootLayA ib nc)
include hL

theorem bootThA_eq {p : U64} {k : ObjKindA} (h : bootThA ib nc p = some k) : p ∈ bootTA ib nc ∧ k = .tcb := by
  unfold bootThA at h
  split_ifs at h with hp
  · cases h; exact ⟨hp, rfl⟩

/-- The heap at an idle TCB. -/
theorem bootKA_tcb {c : Nat} (hc : c < nc) :
    bootKA ib nc (idleTA ib c).bv = some (.tcb (idleTcbA (scRenA (bootMA ib nc) (idleSA ib c)))) := by
  unfold bootKA
  rw [if_neg (idleTA_ne_sc hL hc), if_pos ⟨c, hc, rfl⟩, idleTA_add]

/-- The heap at `idle_sc_ptr`. -/
theorem bootKA_sc0 : bootKA ib nc Fl4SpecA64.idleScPtr = some (.schedContext (idleScObjA (idleTA ib 0).bv) 0) := by
  unfold bootKA; rw [if_pos rfl]

/-- The heap at another core's idle SC. -/
theorem bootKA_sc {c : Nat} (h0 : 0 < c) (hc : c < nc) :
    bootKA ib nc (idleSA ib c).bv = some (.schedContext (idleScObjA (idleTA ib c).bv) 0) := by
  unfold bootKA
  rw [if_neg (idleSA_ne_sc hL hc), if_neg, if_pos ⟨c, h0, hc, rfl⟩, idleSA_sub]
  rintro ⟨d, hd, e⟩; exact idleSA_ne_TA hL hc hd e

/-- What the heap holds: idle TCBs and idle SCs. -/
theorem bootKA_cases {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject} (h : bootKA ib nc p = some ko) :
    (∃ c < nc, p = (idleTA ib c).bv ∧ ∃ sc, ko = .tcb (idleTcbA sc)) ∨ (∃ t, ko = .schedContext (idleScObjA t) 0) := by
  unfold bootKA at h
  split_ifs at h with h1 h2 h3
  · cases h; exact Or.inr ⟨_, rfl⟩
  · cases h; obtain ⟨c, hc, e⟩ := h2; exact Or.inl ⟨c, hc, e, _, rfl⟩
  · cases h; exact Or.inr ⟨_, rfl⟩

/-- `bootKA_cases` at the boot state. -/
theorem bootSA_cases {now : U64} {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject}
    (h : (bootSA ib nc now).kheap p = some ko) :
    (∃ c < nc, p = (idleTA ib c).bv ∧ ∃ sc, ko = .tcb (idleTcbA sc)) ∨ (∃ t, ko = .schedContext (idleScObjA t) 0) := by
  rw [bootSA_kheap] at h; exact bootKA_cases hL h

/-- The affinity of core `c`'s idle TCB is `c`. -/
theorem bootMA_aff {c : Nat} (hc : c < nc) : (bootMA ib nc).tcbAffinity (idleTA ib c).bv = some c := by
  have h : ∃ d, d < nc ∧ (idleTA ib c).bv = (idleTA ib d).bv := ⟨c, hc, rfl⟩
  show (if h : _ then _ else _) = _
  rw [dif_pos h]
  obtain ⟨hd, e⟩ := Classical.choose_spec h
  exact congrArg some (idleTA_inj hL hd hc e.symm)

/-- The renamed name of core `c`'s idle SC: `idle_sc_ptr` for core 0, its address otherwise. -/
theorem bootRen0 : scRenA (bootMA ib nc) (idleSA ib 0) = Fl4SpecA64.idleScPtr := if_pos rfl

theorem bootRen {c : Nat} (h0 : 0 < c) (hc : c < nc) : scRenA (bootMA ib nc) (idleSA ib c) = (idleSA ib c).bv :=
  if_neg fun e => absurd (idleSA_inj hL hc hL.nc0 e) (by omega)

end heap

/-! ## The witness -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ib now : U64} {nc : Nat} {s : S}

/-- The boot slots are null. -/
theorem boot_null (hL : BootLayA ib nc) (hW : BootWordsA st s ib now nc) {y : U64}
    (hy : IsSlotA (bootThA ib nc) y) : capAtA (L.mem s) y = .Null := by
  obtain ⟨p, ⟨r, hr, -⟩ | ⟨ht, i, hi, rfl⟩⟩ := hy
  · exact absurd (bootThA_eq hL hr).2 (by simp)
  · obtain ⟨⟨c, hc, rfl⟩, -⟩ := bootThA_eq hL ht
    exact hW.null c hc i hi

/-- **`StateRelA` at boot.** -/
theorem boot_stateRel (hL : BootLayA ib nc) (hW : BootWordsA st s ib now nc) :
    StateRelA (bootThA ib nc) (L.mem s) (bootSA ib nc now) where
  cnode p r h := absurd (bootThA_eq hL h).2 (by simp)
  tcb t h := by
    obtain ⟨⟨c, hc, rfl⟩, -⟩ := bootThA_eq hL h
    refine ⟨_, bootKA_tcb hL hc, fun i hi => ⟨.nullCap, idleTcbA_slot _ hi, ?_⟩⟩
    rw [hW.null c hc i hi]; exact CapRelA.null

/-- **`CdtRelA` at boot** (the empty ghost). -/
theorem boot_cdtRel (hL : BootLayA ib nc) (hW : BootWordsA st s ib now nc) :
    CdtRelA (bootThA ib nc) (L.mem s) (bootSA ib nc now) ⟨[], fun _ => none⟩ := by
  refine CdtRelA.empty (fun y hy => boot_null hL hW hy) (fun _ => rfl) ?_
  rintro ⟨q, idx⟩ ⟨p, e1, hcn | ⟨ht, i, hi, e2⟩⟩
  · exact absurd (bootThA_eq hL hcn).2 (by simp)
  · obtain ⟨⟨c, hc, rfl⟩, -⟩ := bootThA_eq hL ht
    simp only at e1 e2
    subst e1 e2
    show false = revA (L.mem s) (slotAddrA (idleTA ib c).bv (Fl4SpecA64.ofBl (Fl4SpecA64.tcbCnodeIndex i)))
    rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega), hW.rev c hc i hi]

/-- The current core's node words at boot. -/
theorem boot_node0 (hW : BootWordsA st s ib now nc) (off : U64) : L.nodeAt s (L.cpu s) off = L.nodeAt s 0#u64 off := by
  rw [hW.cpu]

/-- **`SchedRelA` at boot.** -/
theorem boot_schedRel (hL : BootLayA ib nc) (hW : BootWordsA st s ib now nc) :
    SchedRelA (L := L) (bootTA ib nc) (bootCA ib nc) {c | c.val < nc} s (bootSA ib nc now) (bootMA ib nc) where
  core := by rw [hW.cpu]; rfl
  cpuCs := by rw [hW.cpu]; exact hL.nc0
  cur := by
    show (idleTA ib 0).bv = (L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)).bv
    rw [boot_node0 hW, hW.curT 0#u64 hL.nc0]; rfl
  idle := by
    show (idleTA ib 0).bv = (L.mem s (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD)).bv
    rw [boot_node0 hW, hW.idleT 0#u64 hL.nc0]; rfl
  idleOf c hc := by rw [hW.idleT c hc]; rfl
  idleScOf c hc := by rw [hW.idleS c hc]; rfl
  csc := by
    show Fl4SpecA64.idleScPtr = scRenA _ (L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_SC))
    rw [boot_node0 hW, hW.curS 0#u64 hL.nc0]; exact (bootRen0 hL).symm
  act := by
    show Fl4SpecA64.SchedulerAction.resumeCurThread = actOfA (L.mem s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    rw [boot_node0 hW, hW.act]; rfl
  time := by
    show now.bv = (L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME)).bv
    rw [boot_node0 hW, hW.time]
  aff t ht := by
    obtain ⟨c, hc, rfl⟩ := ht
    rw [bootMA_aff hL hc, hW.aff c hc]
  affT p c h := by
    simp only [bootMA] at h
    split_ifs at h with hp
    obtain ⟨d, hd, e⟩ := hp
    exact ⟨idleTA ib d, ⟨d, hd, rfl⟩, e.symm⟩
  tcb t ht := by
    obtain ⟨c, hc, rfl⟩ := ht
    refine ⟨_, bootKA_tcb hL hc, by rw [hW.tst c hc]; rfl, ?_⟩
    rw [hW.tsc c hc]
    show some _ = (if idleSA ib c = 0#u64 then none else some _)
    rw [if_neg (idleSA_ne0 hL hc)]
  sc x hx := by
    obtain ⟨c, hc, rfl⟩ := hx
    rw [hW.scTcb c hc]
    have hz : optRefA (idleTA ib c) = some (idleTA ib c).bv := if_neg (idleTA_ne0 hL hc)
    rw [bootSA_kheap, hz]
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · have e0 : scRenA (bootMA ib nc) (idleSA ib c) = Fl4SpecA64.idleScPtr := by rw [h0]; exact bootRen0 hL
      rw [e0]
      refine ⟨_, _, bootKA_sc0 hL, ?_⟩
      rw [idleScObjA_tcb, h0]
    · rw [bootRen hL h0 hc]
      exact ⟨_, _, bootKA_sc hL h0 hc, idleScObjA_tcb _⟩
  scOff x hx := by
    obtain ⟨c, hc, rfl⟩ := hx
    exact idleSA_ne_sc hL hc

/-- **`PlaceA` at boot.** -/
theorem boot_place (hL : BootLayA ib nc) (hW : BootWordsA st s ib now nc) : PlaceA (bootThA ib nc) (L.ksb s) where
  align p k h := by
    obtain ⟨⟨c, hc, rfl⟩, rfl⟩ := bootThA_eq hL h
    show (idleTA ib c).val % 4096 = 0
    rw [idleTA_val hL hc]; have := hL.al; omega
  fit p k h := by
    obtain ⟨⟨c, hc, rfl⟩, rfl⟩ := bootThA_eq hL h
    show (idleTA ib c).val + 4096 ≤ 2 ^ 64
    rw [idleTA_val hL hc]; have := hL.fit; omega
  apart p q kp kq hp hq hne := by
    obtain ⟨⟨c, hc, rfl⟩, rfl⟩ := bootThA_eq hL hp
    obtain ⟨⟨d, hd, rfl⟩, rfl⟩ := bootThA_eq hL hq
    show (idleTA ib c).val + 4096 ≤ (idleTA ib d).val ∨ (idleTA ib d).val + 4096 ≤ (idleTA ib c).val
    have hcd : c ≠ d := fun e => hne (by rw [e])
    rw [idleTA_val hL hc, idleTA_val hL hd]; omega
  ks p k h := by
    obtain ⟨⟨c, hc, rfl⟩, rfl⟩ := bootThA_eq hL h
    show (idleTA ib c).val + 4096 ≤ (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ (idleTA ib c).val
    rw [idleTA_val hL hc]; have := hW.ksApart; omega

/-- **`JAtZA` at boot.** -/
theorem boot_jAtZA (AR : A → Fl4SpecA64.ArchState → Prop) {a : A} (hL : BootLayA ib nc)
    (hW : BootWordsA st s ib now nc) (hAR : AR a (bootSA ib nc now).archState) :
    JAtZA (L := L) AR (bootZA ib nc) s a (bootSA ib nc now) (bootMA ib nc) where
  st := boot_stateRel hL hW
  cdt := boot_cdtRel hL hW
  sch := boot_schedRel hL hW
  ar := hAR
  place := boot_place hL hW
  thT t := ⟨fun h => (bootThA_eq hL h).1, fun h => if_pos h⟩
  csN := ⟨nc, hL.nc0, hL.nc128, fun _ => Iff.rfl⟩
  idleT c hc := by rw [hW.idleT c hc]; exact ⟨_, hc, rfl⟩
  idleC c hc := by rw [hW.idleS c hc]; exact ⟨_, hc, rfl⟩
  curT c hc := by rw [hW.curT c hc]; exact ⟨_, hc, rfl⟩
  cscC c hc := by rw [hW.curS c hc]; exact ⟨_, hc, rfl⟩
  ksFit := hW.ksFit

/-- **The extension records at boot** (no VCPU, Stage-2 root or high window; every slot null). -/
theorem boot_ext (hL : BootLayA ib nc) (hW : BootWordsA st s ib now nc) :
    VcpuCoreA (L := L) (bootZA ib nc) s (bootSA ib nc now) ∧ Stage2CoreA (L := L) (bootZA ib nc) s (bootSA ib nc now) ∧
      HighVSpaceCoreA (L := L) (bootZA ib nc) s (bootSA ib nc now) := by
  refine ⟨⟨fun _ h => absurd h (Set.notMem_empty _), fun p x h => ?_, fun t ht => ?_,
      fun y hy p e => by rw [boot_null hL hW hy] at e; cases e⟩,
    ⟨fun _ h => absurd h (Set.notMem_empty _), fun p es h => ?_,
      fun y hy p l mp asid va e => by rw [boot_null hL hW hy] at e; cases e⟩,
    ⟨fun _ h => absurd h (Set.notMem_empty _), fun p l1 h => ?_,
      fun y hy p mp asid e => by rw [boot_null hL hW hy] at e; cases e⟩⟩
  · rcases bootSA_cases hL h with ⟨_, _, _, _, e⟩ | ⟨_, e⟩ <;> cases e
  · obtain ⟨c, hc, rfl⟩ := ht
    refine ⟨_, bootKA_tcb hL hc, ?_, ?_⟩
    · show none = optRefA _; rw [hW.vcpu c hc]; rfl
    · show none = optRefA _; rw [hW.runV c hc]; rfl
  · rcases bootSA_cases hL h with ⟨_, _, _, _, e⟩ | ⟨_, e⟩ <;> cases e
  · rcases bootSA_cases hL h with ⟨_, _, _, _, e⟩ | ⟨_, e⟩ <;> cases e

/-- **`SInvXA` at boot**, at `nc` cores. -/
theorem boot_sinvXA (hL : BootLayA ib nc) : SInvXA (bootSA ib nc now) (bootMA ib nc) nc where
  mc := ⟨hL.nc0, fun c d hc hd e => idleTA_inj hL hc hd e, fun c d hc hd e => idleSA_inj hL hc hd e,
    fun t c h => by
      simp only [bootMA] at h
      split_ifs at h with hp
      cases h; exact (Classical.choose_spec hp).1⟩
  view := rfl
  curTcb := ⟨_, bootKA_tcb hL hL.nc0⟩
  idleTcb := ⟨_, bootKA_tcb hL hL.nc0, rfl⟩
  onlyIdle t x h _ := by
    rcases bootSA_cases hL h with ⟨c, hc, e, -⟩ | ⟨_, e⟩
    · exact ⟨c, hc, e⟩
    · cases e
  idleSc := ⟨_, _, _, bootKA_tcb hL hL.nc0, by rw [bootRen0 hL]; rfl, bootKA_sc0 hL, rfl⟩
  curSc := ⟨_, _, bootKA_sc0 hL⟩
  ctQ _ _ h := by cases h
  idleQ _ _ _ _ h := by cases h
  rq _ _ _ h := by cases h
  rls _ h := by cases h
  rpos p y k h := by
    rcases bootSA_cases hL h with ⟨_, _, _, _, e⟩ | ⟨t, e⟩
    · cases e
    · cases e; simp [idleScObjA]

/-- **The early non-vacuity witness** (module docstring): at FL4's boot words `hW` [J] and layout `hL` [J], with
the arch relation at boot `hAR` [P], `JAtZAX ∧ SInvXA` hold jointly at `nc` cores. -/
theorem jbootA (AR : A → Fl4SpecA64.ArchState → Prop) {a : A} (hL : BootLayA ib nc)
    (hW : BootWordsA st s ib now nc) (hAR : AR a (bootSA ib nc now).archState) :
    JAtZAX (L := L) AR (bootZA ib nc) s a (bootSA ib nc now) (bootMA ib nc) ∧
      SInvXA (bootSA ib nc now) (bootMA ib nc) nc :=
  ⟨⟨boot_jAtZA AR hL hW hAR, boot_ext hL hW⟩, boot_sinvXA hL⟩

end

end

end Fl4ProofsA64.P3
