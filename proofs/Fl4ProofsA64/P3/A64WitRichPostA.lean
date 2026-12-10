/-
P3 (aarch64, A64 P7, line `rich`, E10 shared): **the post-`schedule` rich state and `JSyscallA` there.**

`richWS c0 1 r now mt sl uw` (`P3/A64WitRichStA`: `witM`'s nine words over `w1r`'s memory; the root TCB `TS_RUNNING`, bound to `vb`)
against `richWSA`, `richWZA`, with J5 / J7 concrete: `rich_syscallA` (the rich analogue of `wit_syscallA`), carried from
`rich_jStage3EntryA` by `JStage3A.of_stepFinA` across the nine changed words. Port of `P3/A64WitStA` / `JA` / `RecA` / `SyscA`.

Hypotheses: those of `rich_jStage3EntryA`. Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64WitRichStage3A
import Fl4ProofsA64.P3.A64WitSyscA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.RP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add
variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}
local notation "S1" => richS KB IB 1 r now mt sl uw
local notation "S2" => richWS c0 1 r now mt sl uw
local notation "H1" => richH KB IB 1
local notation "σ1" => richSUA KB IB 1 now mt sl uw
local notation "σ2" => richWSA c0 KB IB 1 now mt sl uw
local notation "M1" => richMA IB 1
local notation "KTH" => KtH (richH KB IB 1) {bwv KTb}
local notation "OS1" => richOS KB IB 1
local notation "ZW" => richWZA KB IB 1
local notation "ZR" => richZA KB IB 1
local notation "PPw" => w1Pp

theorem richWS_m {a : U64} (hal : Aligned a) :
    bL.mem S2 a = witM c0 (richFM 1 (w1M KB IB 1 r now mt sl uw)) a := BS.of_m _ _ _ hal

theorem mem2 {b : U64} (h : ¬ WitW b) : bL.mem S2 b = bL.mem S1 b := by
  refine BS.of_m_congr _ (fun _ => ?_)
  exact witM_keep h

theorem ksb2 : bL.ksb S2 = KB := rfl
theorem ksb1 : bL.ksb S1 = KB := rfl
theorem cpu2 : bL.cpu S2 = 0#u64 := rfl
theorem cpu1 : bL.cpu S1 = 0#u64 := rfl

theorem writes12 : WritesIn bst S1 S2 WitW := ⟨rfl, rfl, fun _ _ h => mem2 h⟩

theorem nodeAt21 (c o : U64) : bL.nodeAt S2 c o = bL.nodeAt S1 c o := nodeAt_of_ksb (by rfl) c o

theorem nodeV {c o : U64} (hc : c.val ≤ 128) (ho : o.val < 4288) :
    (bL.nodeAt S1 c o).val = KBn + 223488 + c.val * 4288 + o.val := by
  have e : bL.nodeAt S1 c o = bL.nodeAt (bootS KB IB 1 r now mt) c o := nodeAt_of_ksb (by rfl) c o
  rw [e, nodeAt_bv (r := r) (now := now) (mt := mt) lay0 hc ho, kbv]

/-- A node word other than core 0's `CUR_THREAD`, `SCHED_ACTION`, `CUR_SC`. -/
theorem node_keep {c o : U64} (hc : c.val < 128) (ho : o.val < 4288)
    (h : c.val = 0 → o.val ≠ 0 ∧ o.val ≠ 16 ∧ o.val ≠ 24) :
    bL.mem S2 (bL.nodeAt S1 c o) = bL.mem S1 (bL.nodeAt S1 c o) := by
  refine mem2 fun w => ?_
  have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := c) (o := o) (by omega) ho
  unfold WitW at w
  omega

/-! ## Where the objects lie -/

/-- A TCB is an idle TCB, the root TCB or `tv`. -/
theorem tcbLoc {t : U64} (ht : t ∈ (H1).tcbs) :
    (IBn ≤ t.val ∧ t.val + 4096 ≤ IBn + 1 * 8192) ∨ t.val = RTb ∨ t.val = TVn := by
  rcases rich_T3 lay1 layA ht with ⟨h, -⟩ | e | e
  · rcases w1H_tcbs lay1 h with ⟨c, hc, e⟩ | e
    · rw [ibv] at e; exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl e)
  · rw [e, vRT]; exact Or.inr (Or.inl rfl)
  · rw [e, vTV]; exact Or.inr (Or.inr rfl)

/-- An SC is an idle SC or the root SC. -/
theorem rsc1 : bwv SCb ∈ (H1).scs := by
  obtain ⟨z, hz⟩ := (w1_rsc : bwv SCb ∈ (w1H KB IB 1).scs)
  exact ⟨z, richH_of_w1 lay1 hz⟩

theorem scLoc {c : U64} (hc : c ∈ (H1).scs) :
    (IBn + 4096 ≤ c.val ∧ c.val + 4096 ≤ IBn + 1 * 8192 ∧ (H1).scBits c = 8) ∨ (c = bwv SCb ∧ (H1).scBits c = 7) := by
  have hc' := richScs_cases hc
  have e : (H1).scBits c = (w1H KB IB 1).scBits c := by
    obtain ⟨z, hz⟩ := hc'
    unfold Heap.scBits
    have := richH_of_w1 lay1 hz
    rw [this, hz]
  rw [e]
  exact Wit.scLoc hc'

theorem tcbFit {t : U64} (ht : t ∈ (H1).tcbs) : t.val + 4096 < 2 ^ 64 := by
  rcases tcbLoc ht with h | h <;> omega

theorem fldV {t K : U64} (ht : t ∈ (H1).tcbs) (hK : K.val < 4096) : (wa t K).val = t.val + K.val := by
  have := tcbFit ht
  rw [wa_valm]
  exact Nat.mod_eq_of_lt (by omega)

/-- A TCB word other than the root TCB's registers `x0`–`x5`. -/
theorem fld_keep {t K : U64} (ht : t ∈ (H1).tcbs) (hK : K.val < 4096) (h : t.val = RTb → K.val < 256 ∨ 552 ≤ K.val) :
    bL.mem S2 (wa t K) = bL.mem S1 (wa t K) := by
  refine mem2 fun w => ?_
  rw [WitW, fldV ht hK] at w
  rcases tcbLoc ht with l | l | l <;> omega

/-- A TCB field from offset 552 (past the register file). -/
theorem fld_hi {t K : U64} (ht : t ∈ (H1).tcbs) (hK : K.val < 4096) (h : 552 ≤ K.val) :
    bL.mem S2 (wa t K) = bL.mem S1 (wa t K) := fld_keep ht hK fun _ => Or.inr h

theorem scA2 {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem S2 (scA t) = bL.mem S1 (scA t) :=
  fld_hi ht (by simp) (by simp)
theorem stA2 {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem S2 (stA t) = bL.mem S1 (stA t) := by
  rw [stA_eq]; exact fld_hi ht (by simp) (by simp)
theorem inqA2 {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem S2 (inqA t) = bL.mem S1 (inqA t) :=
  fld_hi ht (by simp) (by simp)
theorem affA2 {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem S2 (affA t) = bL.mem S1 (affA t) :=
  fld_hi ht (by simp) (by simp)
theorem prioA2 {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem S2 (prioA t) = bL.mem S1 (prioA t) :=
  fld_hi ht (by simp) (by simp)

/-- A word below the idle area's end that is not in core 0's node, or in the root-task block outside the root TCB. -/
theorem ks_keep {b : U64} (h : b.val < KBn + 223488 ∨ (KBn + 223520 ≤ b.val ∧ b.val < RTb + 256) ∨ RTb + 552 ≤ b.val) :
    bL.mem S2 b = bL.mem S1 b := by
  refine mem2 fun w => ?_
  unfold WitW at w
  omega

theorem ksw_keep {o : U64} (ho : o.val < 223488) : bL.mem S2 (wa KB o) = bL.mem S1 (wa KB o) := by
  refine ks_keep (Or.inl ?_)
  rw [wa_valm, kbv]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem scW_keep {c o : U64} (hc : c ∈ (H1).scs) (ho : o.val < 128) : bL.mem S2 (wa c o) = bL.mem S1 (wa c o) := by
  have v : (wa c o).val = c.val + o.val := by
    rw [wa_valm]
    refine Nat.mod_eq_of_lt ?_
    rcases scLoc hc with h | ⟨h, -⟩
    · omega
    · rw [h, vSC]; omega
  refine ks_keep ?_
  rw [v]
  rcases scLoc hc with h | ⟨h, -⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · rw [h, vSC]; exact Or.inr (Or.inr (by omega))

/-! ## The new scheduler words -/

theorem curW2 : bL.curW S2 = bwv RTb := by
  have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64)
    (o := layout.node.CUR_THREAD) (by simp) (by simp [layout.node.CUR_THREAD])
  have hal : Aligned (bL.nodeAt S2 0#u64 layout.node.CUR_THREAD) := by
    rw [nodeAt21]; show (bL.nodeAt S1 0#u64 layout.node.CUR_THREAD).val % 8 = 0
    rw [v]; simp [layout.node.CUR_THREAD]
  change bL.mem S2 (bL.nodeAt S2 0#u64 layout.node.CUR_THREAD) = _
  rw [richWS_m hal, nodeAt21]
  unfold witM
  rw [if_pos (by rw [v]; simp [layout.node.CUR_THREAD])]

theorem actW2 : bL.actionW S2 = 0#u64 := by
  have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64)
    (o := layout.node.SCHED_ACTION) (by simp) (by simp [layout.node.SCHED_ACTION])
  have e : (bL.nodeAt S1 0#u64 layout.node.SCHED_ACTION).val = KBn + 223504 := by
    rw [v]; simp [layout.node.SCHED_ACTION]
  have hal : Aligned (bL.nodeAt S2 0#u64 layout.node.SCHED_ACTION) := by
    rw [nodeAt21]; show (bL.nodeAt S1 0#u64 layout.node.SCHED_ACTION).val % 8 = 0
    rw [e]
  change bL.mem S2 (bL.nodeAt S2 0#u64 layout.node.SCHED_ACTION) = _
  rw [richWS_m hal, nodeAt21]
  unfold witM
  rw [if_neg (by omega), if_pos e]

theorem cscW2 : bL.cscW S2 = bwv SCb := by
  have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64)
    (o := layout.node.CUR_SC) (by simp) (by simp [layout.node.CUR_SC])
  have e : (bL.nodeAt S1 0#u64 layout.node.CUR_SC).val = KBn + 223512 := by
    rw [v]; simp [layout.node.CUR_SC]
  have hal : Aligned (bL.nodeAt S2 0#u64 layout.node.CUR_SC) := by
    rw [nodeAt21]; show (bL.nodeAt S1 0#u64 layout.node.CUR_SC).val % 8 = 0
    rw [e]
  change bL.mem S2 (bL.nodeAt S2 0#u64 layout.node.CUR_SC) = _
  rw [richWS_m hal, nodeAt21]
  unfold witM
  rw [if_neg (by omega), if_neg (by omega), if_pos e]

theorem idleW2 : bL.idleW S2 = bL.idleW S1 := by
  change bL.mem S2 (bL.nodeAt S2 0#u64 layout.node.IDLE_THREAD) = bL.mem S1 (bL.nodeAt S1 0#u64 layout.node.IDLE_THREAD)
  rw [nodeAt21]
  exact node_keep (by simp) (by simp [layout.node.IDLE_THREAD]) fun _ => by simp [layout.node.IDLE_THREAD]

/-! ## Root TCB words -/

theorem rtMem1 : bwv RTb ∈ (H1).tcbs := rich_rtT lay1

theorem rt_word {o : U64} {k : Nat} (hk : o.val = k) (h : k < 4096) (h2 : k ≠ 3664 := by omega) (h3 : k + 8 ≤ 4096 := by omega) :
    bL.mem S1 (wa (bwv RTb) o) = rtW IB k := by
  have v := fldV (t := bwv RTb) (K := o) rtMem1 (by omega)
  refine richMem_val (fun hal => ?_) (fun hna => rtW_un ?_)
  · have e1 := rich_old (kb := KB) (ib := IB) (nc := 1) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
      (b := wa (bwv RTb) o) (by norm_num) (Or.inr ⟨by rw [v, vRT]; omega, by rw [v, vRT]; omega, by rw [v, vRT]; omega⟩)
    exact (richMem hal).symm.trans (e1.trans ((w1S_m hal).trans (w1M_rt lay1 h (by rw [v, vRT, hk]))))
  · have : ¬ (wa (bwv RTb) o).val % 8 = 0 := hna
    rw [v, vRT, hk] at this; omega

theorem rt_scA1 : bL.mem S1 (scA (bwv RTb)) = bwv SCb :=
  (rt_word (o := 3464#u64) (k := 3464) (by simp) (by omega)).trans (by simp [rtW])

theorem rt_stA1 : bL.mem S1 (stA (bwv RTb)) = 1#u64 := by
  rw [stA_eq]; exact (rt_word (k := 3328) (by simp) (by omega)).trans (by simp [rtW])

theorem rt_affA1 : bL.mem S1 (affA (bwv RTb)) = 0#u64 :=
  (rt_word (o := 3520#u64) (k := 3520) (by simp) (by omega)).trans (by simp [rtW])

/-! ## Root TCB slots (shared by every witness's reads) -/

/-- A root TCB slot is not changed by the witness's nine words. -/
theorem capS2_ts {i : U64} (hi : i.val < 7) : capA bst S2 (slotIdx (bwv RTb) i) = capA bst S1 (slotIdx (bwv RTb) i) := by
  have v : (slotIdx (bwv RTb) i).val = RTb + 32 * i.val := by
    have e : slotIdx (bwv RTb) i = ts i := rfl
    rw [e, ts_val (by omega)]
    omega
  have h8 : (wa (slotIdx (bwv RTb) i) 8#u64).val = RTb + 32 * i.val + 8 := by
    rw [wa_valm, v]; simp; omega
  have e1 : bL.mem S2 (slotIdx (bwv RTb) i) = bL.mem S1 (slotIdx (bwv RTb) i) :=
    ks_keep (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have e2 : bL.mem S2 (wa (slotIdx (bwv RTb) i) 8#u64) = bL.mem S1 (wa (slotIdx (bwv RTb) i) 8#u64) :=
    ks_keep (Or.inr (Or.inl ⟨by omega, by omega⟩))
  unfold capA
  rw [e1, e2]

theorem tcbSlot_ok (i : U64) (hi : i.val < 7) : obj.Tcb.slot (bwv RTb) i = ok (slotIdx (bwv RTb) i) := by
  have z : layout.cte.SIZE = 32#u64 := by simp [layout.cte.SIZE]
  unfold obj.Tcb.slot slotIdx
  simp only [lift, bind_ok, z]

theorem curOf0 : (ZW).curOf 0 = specPtr (bwv RTb) := by simp [richWZA]
theorem curScOf0 : (ZW).curScOf 0 = specPtr (bwv SCb) := by simp [richWZA]
theorem curOfNe {k : Fl4SpecA64.CoreId} (h : k ≠ 0) : (ZW).curOf k = (ZR).curOf k := by
  simp [richWZA, Function.update_of_ne h]
theorem curScOfNe {k : Fl4SpecA64.CoreId} (h : k ≠ 0) : (ZW).curScOf k = (ZR).curScOf k := by
  simp [richWZA, Function.update_of_ne h]

/-- The two heaps agree off the root TCB. -/
theorem kh_cases (p : Fl4SpecA64.ObjRef) :
    (σ2).kheap p = (σ1).kheap p ∨
      (p = specPtr (bwv RTb) ∧ (σ1).kheap p = some (.tcb rootTcbBA) ∧ (σ2).kheap p = some (.tcb (witTcbRA c0))) := by
  by_cases h : p = specPtr (bwv RTb)
  · subst h
    exact Or.inr ⟨rfl, richK_rt, Function.update_self _ _ _⟩
  · exact Or.inl (Function.update_of_ne h _ _)

theorem kh_obj {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject} (hk : ∀ x, ko ≠ .tcb x) :
    (σ2).kheap p = some ko ↔ (σ1).kheap p = some ko := by
  rcases kh_cases (now := now) (mt := mt) (sl := sl) (uw := uw) p with e | ⟨-, e1, e2⟩
  · rw [e]
  · rw [e1, e2]
    constructor <;> intro h <;> exact absurd (Option.some.inj h).symm (hk _)

/-- A TCB of `σ2` is `σ1`'s, or the root TCB with the new registers. -/
theorem kh_back {p : Fl4SpecA64.ObjRef} {y : Fl4SpecA64.Tcb} (h : (σ2).kheap p = some (.tcb y)) :
    ∃ x, (σ1).kheap p = some (.tcb x) ∧ (y = x ∨ (x = rootTcbBA ∧ y = witTcbRA c0)) := by
  rcases kh_cases (now := now) (mt := mt) (sl := sl) (uw := uw) p with e | ⟨-, e1, e2⟩
  · exact ⟨y, e ▸ h, Or.inl rfl⟩
  · rw [e2] at h
    cases h
    exact ⟨_, e1, Or.inr ⟨rfl, rfl⟩⟩

theorem kh_fwd {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb} (h : (σ1).kheap p = some (.tcb x)) :
    ∃ y, (σ2).kheap p = some (.tcb y) ∧ (y = x ∨ (x = rootTcbBA ∧ y = witTcbRA c0)) := by
  rcases kh_cases (now := now) (mt := mt) (sl := sl) (uw := uw) p with e | ⟨-, e1, e2⟩
  · exact ⟨x, e.trans h, Or.inl rfl⟩
  · rw [e1] at h
    cases h
    exact ⟨_, e2, Or.inr ⟨rfl, rfl⟩⟩

theorem kh_rt : (σ2).kheap (specPtr (bwv RTb)) = some (.tcb (witTcbRA c0)) := Function.update_self _ _ _

/-- The caps of every spec slot are kept. -/
theorem capAt_eq (c : Fl4SpecA64.CslotPtr) : specCapAtA σ2 c = specCapAtA σ1 c := by
  rcases kh_cases (now := now) (mt := mt) (sl := sl) (uw := uw) c.1 with e | ⟨-, e1, e2⟩
  · unfold specCapAtA; rw [e]
  · unfold specCapAtA; rw [e1, e2]; rfl

theorem specSched : SpecSchedA σ1 σ2 where
  kh p := by
    rcases kh_cases (now := now) (mt := mt) (sl := sl) (uw := uw) p with e | ⟨-, e1, e2⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨_, _, e1, e2, rfl, rfl, rfl⟩)
  irqS := rfl
  irqN := rfl
  asid := rfl
  vcur := rfl
  cdt := rfl
  orig := rfl

theorem ssz : SSzA σ1 σ2 := fun _ y _ h => ⟨y, (kh_obj (fun _ e => by cases e)).1 h⟩

theorem qkeep : QKeepA σ1 σ2 where
  prio t y h := by
    obtain ⟨x, hx, c⟩ := kh_back h
    refine ⟨x, hx, ?_⟩
    rcases c with rfl | ⟨rfl, rfl⟩ <;> rfl
  ep p x h := ⟨x, (kh_obj (fun _ e => by cases e)).1 h, List.Sublist.refl _⟩
  ntfn p x h := ⟨x, (kh_obj (fun _ e => by cases e)).1 h, List.Sublist.refl _⟩
  sc p y k h := ⟨y, k, (kh_obj (fun _ e => by cases e)).1 h, fun h => ⟨h, id⟩⟩
  rt p y h := ⟨y, (kh_obj (fun _ e => by cases e)).1 h, id⟩
  dom := DomKeepA.ofKey rfl

/-! ## The heap has no endpoint, notification or reply -/

section heap

theorem w1H_kinds {q : U64} {k : HKind} (h : (H1) q = some k) : k ≠ .ep ∧ k ≠ .ntfn ∧ k ≠ .reply := by
  unfold richH at h
  split_ifs at h <;> first
    | exact Wit.w1H_kinds h
    | (cases h; exact ⟨fun e => (by cases e), fun e => (by cases e), fun e => (by cases e)⟩)

end heap

/-! ## The record, at an arbitrary arch state type -/

/-- `JAtZAX` at the trivial arch relation does not depend on the arch state. -/
theorem JAtZAX_ofUnitAR {A : Type} (a : A) {Z : XSetsA} {s : BS} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (h : JAtZAX (L := bL) (fun (_ : Unit) _ => True) Z s () σ m) :
    JAtZAX (L := bL) (fun (_ : A) _ => True) Z s a σ m :=
  ⟨{ h.1 with ar := trivial }, h.2.1, h.2.2.1, h.2.2.2⟩

/-- **The base record over the plain heap** (trivial `J5` / `J7`). -/
theorem rich_stage3_baseG {A : Type} (a : A) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) :
    JStage3EntryA bst (A := A) (fun _ _ => True) (richZA KB IB 1) (richH KB IB 1) (richOS KB IB 1) w1U
      (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA
      (fun _ => []) (w1SchedScCoreA IB) 1 (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True)
      (richS KB IB 1 r now mt sl uw) a (richSUA KB IB 1 now mt sl uw) (richMA IB 1) := by
  have hW : W1W KB IB 1 r now mt sl uw := rich_W1W h1 hsl hr
  have P := lay1
  have hL := layA
  have hK := layK
  have hdk : DVn + 4096 ≤ (KB : U64).val := by rw [kbv]; norm_num
  have hdi : DVn + 4096 ≤ (IB : U64).val := by rw [ibv]; norm_num
  have eB := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
  have g1 : RichG1 bst (fun (_ : A) _ => True) (richZA KB IB 1) (richH KB IB 1) (richOS KB IB 1) w1U
      (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA
      (fun _ => []) (w1SchedScCoreA IB) 1 (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True)
      (richS KB IB 1 r now mt sl uw) a (richSUA KB IB 1 now mt sl uw) (richMA IB 1) :=
    { sys := ⟨⟨richH_ok P, ⟨⟨_, _, rich_sqi P⟩, rich_bound P, rich_xinv P, rich_sgok P, rich_scsok P⟩, rich_osOK P,
          rich_userOK P, (by
              have h := rich_vsTy (kb := KB) (ib := IB) (nc := 1) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
              rw [rich_poolEq (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P] at h
              exact h), by
            change (KB : U64).val + 788736 ≤ 2 ^ 64
            rw [kbv]; norm_num⟩, rich_sysL P⟩
      tcbs := rfl
      scs := rfl
      ap := rich_slotApA P
      ko := rich_ko P
      ptH := fun p hp => rich_ptH P p (hp.imp id (fun h => rich_s1 h))
      setsInH := rich_setsInH P
      finCov := ⟨fun q r' cs hk wf => (rich_finCov (kb := KB) (ib := IB) (nc := 1) (now := now) (mt := mt) (sl := sl) layA layK P).cnode q r' cs hk wf,
        fun q x hk => (rich_finCov (kb := KB) (ib := IB) (nc := 1) (now := now) (mt := mt) (sl := sl) layA layK P).tcb q x hk⟩
      thPos := fun p z h => rich_thPos h
      heapWin := rich_heapWin P canon1.1 canon1.2.1 canon1.2.2
      coresAll := rich_coresAll P (le_of_eq h1) }
  have g2 : RichG2 bst (fun (_ : A) _ => True) (richZA KB IB 1) (richH KB IB 1) (richOS KB IB 1) w1U
      (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA
      (fun _ => []) (w1SchedScCoreA IB) 1 (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True)
      (richS KB IB 1 r now mt sl uw) a (richSUA KB IB 1 now mt sl uw) (richMA IB 1) :=
    { j := JAtZAX_withUmA (JAtZAX_ofUnitAR a (rich_j hL hK P hW hI)) (userBytesA uw)
      poolOff := rich_poolOff P
      objAlloc := rich_objAlloc hdk hdi hL hK P
      idleAnchor := rich_idleAnchor P hW
      origLive := rich_origLive hL hK P
      nullOrig := rich_nullOrig
      capTy := rich_capTy P hW
      frTh := rich_frTh hL hK P
      frBase := rich_frBase P hW
      devFr := rich_devFr P _
      fhOK := rich_fhOK P hW
      vfh := rich_vfh P hW
      zwf := rich_zwf hL hK P
      utWin := rich_utWin P hW
      devWin := rich_devWin P hW
      userFr := rich_userFr P hW
      tabInj := rich_tabInj hW
      ptCapIn := rich_ptCapIn hL hK P hW
      zombieNoVcpu := rich_zombieNoVcpu P
      zombieTcb := rich_zombieTcb P
      zombieBnd := rich_zombieBnd P
      devUtOff := rich_devUtOff hdk hdi hL hK P
      deadExt := rich_deadExt P hW
      specFree := rich_specFree hdk hdi hL hK P
      utBlk := rich_utBlk hW P
      specZero := rich_specZero hW P
      bfSpec := hW.bfSpec }
  have g3 : RichG3 bst (fun (_ : A) _ => True) (richZA KB IB 1) (richH KB IB 1) (richOS KB IB 1) w1U
      (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA
      (fun _ => []) (w1SchedScCoreA IB) 1 (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True)
      (richS KB IB 1 r now mt sl uw) a (richSUA KB IB 1 now mt sl uw) (richMA IB 1) :=
    { pp := rfl
      s1 := fun q h => Or.inl (rich_s1 h)
      tabS1 := fun q h => rich_tabOff hL hK P hW (rich_s1 h)
      tabExt := rich_tabExt hL hK P hW
      unmPt := unmPt_kh (σ := richSA KB IB 1 now mt sl) rfl (rich_unmPt hL hK P hW)
      vsOk := rich_vsOk0 P
      bufVs := rich_bufVs0 P
      bufOff := rich_bufOff P hW
      vsVc := rich_vsVc P }
  have g4 := richG4 (A := A) (AR := fun _ _ => True) (a := a) (OS := richOS KB IB 1) (U := w1U)
    (Ac := (richH KB IB 1).scs) (Pp := w1Pp) (Tb := richTbS) (Lv := richLvS)
    (J5 := fun _ _ _ _ _ _ => True) (J7 := fun _ _ _ _ _ _ => True) (r := r) (now := now) (mt := mt) (sl := sl)
    (uw := uw) h1 hsl hr (rich_thT hL hK P hW) (rich_place hL hK P hW)
  have g5 := rich_g5 (A := A) (AR := fun _ _ => True) (H := richH KB IB 1) (U := w1U) (Ac := (richH KB IB 1).scs)
    (Pp := w1Pp) (Tb := richTbS) (Lv := richLvS) (ia := (IB : U64).val) (ie := (IB : U64).val + 1 * 8192)
    (N := ∅) (E := ∅) (Rp := ∅) (Bf := w1BfA) (stack := fun _ => []) (κ := w1SchedScCoreA IB) (n := 1)
    (J5 := fun _ _ _ _ _ _ => True) (J7 := fun _ _ _ _ _ _ => True) (a := a) (m := richMA IB 1)
    (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hL
  have R := RichRec.mk g1 g2 g3 g4 g5 ⟨trivial, trivial⟩
  have J := JStage3A.ofRich (st := bst) (R := R)
  have ent := rich_entry (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P
  exact { J with
    curInv := ent.1
    offOK := ent.2.1
    offReady := ent.2.2.1
    actIdle := ent.2.2.2.1
    curScNotIdle := fun h => absurd rfl h
    validTime := BitVec.le_refl _
    sact := ent.2.2.2.2 }

/-- **`rich_jStage3EntryA`**: the whole-record witness at `w1r` (heap with the kernel table, true `J5` / `J7`). -/
theorem rich_jStage3EntryAG {A : Type} (a : A) (ar : machine.Arch A) (n : U64) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) (hn : n.val = 40) :
    JStage3EntryA bst (A := A) (fun _ _ => True) (richZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb})
      (richOS KB IB 1) w1U (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val
      ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) 1 (J5A bst)
      (J7A bst (J7R2A bst (w1Ar ar) n)) (richS KB IB 1 r now mt sl uw) a (richSUA KB IB 1 now mt sl uw)
      (richMA IB 1) := by
  have P := lay1
  refine (rich_stage3_baseG a (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) h1 hsl hr hI).addKt
    (KtOut.noUb (rich_ktOut (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P))
    (fun v hv => ?_) (fun q hq b hb => ?_)
    (fun q hq => by
      have hq' := ktv hq
      have eB := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
      omega)
    (fun y hy p size rights mapped ept asid va h => ?_)
    (rich_J5A layA layK P _ _)
    (rich_J7A_of P _ _ _ (rich_J7R2A ar P n hn _ _))
  · rcases richV_cases hv with rfl | rfl
    · rw [vVB]; norm_num
    · rw [vVR]; norm_num
  · have hq' := ktv hq
    obtain ⟨-, h1, h2⟩ := hb
    omega
  · rcases rcap_cases P hy with ⟨hx, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
    · rw [e] at h; exact (w1_noDevFrA lay1 hx h).elim
    · rw [e] at h
      rcases newC_cap_cases hk rfl with e' | e' | e' | e' | e' <;> rw [e'] at h <;> cases h
    · rw [e] at h; simp [vcC] at h
    · rw [e] at h; simp [devC] at h
    · rw [e] at h; cases h
    · rw [e] at h; simp [tvC] at h


/-! ## The record -/

section rec

theorem kth_kinds {q : U64} {k : HKind} (h : (KTH) q = some k) : k ≠ .ep ∧ k ≠ .ntfn ∧ k ≠ .reply := by
  by_cases c : q ∈ ({bwv KTb} : Set U64)
  · rw [KtH.kt _ c] at h
    cases h
    exact ⟨fun e => (by cases e), fun e => (by cases e), fun e => (by cases e)⟩
  · have e : (KTH) q = (H1) q := Heap.add_of_not c
    exact w1H_kinds (e ▸ h)

variable {A : Type} {ar : machine.Arch A} {n : U64} {a : A}
variable
  (J : JStage3EntryA bst (A := A) (fun _ _ => True) (richZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1)
    w1U (richH KB IB 1).scs w1Pp richTbS richLvS
    (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => [])
    (w1SchedScCoreA IB) 1 (J5A bst) (J7A bst (J7R2A bst (w1Ar ar) n)) (richS KB IB 1 r now mt sl uw) a
    (richSUA KB IB 1 now mt sl uw) (richMA IB 1))
include J

theorem hT {t : U64} (ht : t ∈ (KTH).tcbs) : t ∈ (H1).tcbs := by rw [J.tcbs] at ht; exact ht
theorem hT' {t : U64} (ht : t ∈ (H1).tcbs) : t ∈ (KTH).tcbs := by rw [J.tcbs]; exact ht
theorem hTeq : (KTH).tcbs = (H1).tcbs := J.tcbs
theorem hSeq : (KTH).scs = (H1).scs := J.scs

theorem scBitsEq {c : U64} (hc : c ∈ (H1).scs) : (KTH).scBits c = (H1).scBits c := by
  have hc' : c ∈ (KTH).scs := by rw [hSeq J]; exact hc
  obtain ⟨z, hz⟩ := hc'
  have n' : c ∉ ({bwv KTb} : Set U64) := fun m => by
    rw [KtH.kt _ m] at hz; cases hz
  have e : (KTH) c = (H1) c := Heap.add_of_not n'
  unfold Heap.scBits
  rw [e]

/-- A word of `Ω` is not changed. -/
theorem omega_keep {b : U64} (hb : b ∈ (KTH).omega) : ¬ WitW b := by
  obtain ⟨⟨Q, R, q⟩, -⟩ := J.sys.ent.bxi
  have o := q.omega b hb
  intro w
  have c0 : (0#u64 : U64) ∈ bootCs 1 := q.cur
  have t := o.2.1 (bwv RTb) (hT' J rtMem1)
  have nd := o.2.2 0#u64 c0
  have e : bL.nodeBase S1 0#u64 = KBn + 223488 := by
    simp [LawfulStore.nodeBase, ksb1, kbv]
  rw [e] at nd
  rw [vRT] at t
  unfold WitW at w
  omega

theorem omegaMem {b : U64} (hb : b ∈ (KTH).omega) : bL.mem S2 b = bL.mem S1 b := mem2 (omega_keep J hb)

/-- A TCB word at an offset from 552 is not changed (heap-side form). -/
theorem tfld {t K : U64} (ht : t ∈ (KTH).tcbs) (h : 552 ≤ K.val) (hK : K.val < 4096) :
    bL.mem S2 (wa t K) = bL.mem S1 (wa t K) := fld_hi (hT J ht) hK h

theorem sqi2 {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv bst (KTH).tcbs (bootCs 1) (KTH).omega (KTH) S1 Q R) :
    SchedQueuesInv bst (KTH).tcbs (bootCs 1) (KTH).omega (KTH) S2 Q R := by
  have hTP := h.tcbs
  have act0 : bL.actionW S2 = 0#u64 := actW2
  refine inv_of_agree h (by rfl) (by rfl) (fun y hy => ⟨?_, ?_⟩) (fun c hc o ho _ h3 => ?_)
    (fun y hy => inqA2 (hT J hy)) (fun y hy => affA2 (hT J hy))
    (fun y hy => Or.inl (prioA2 (hT J hy))) (Or.inl act0)
    (fun y hy => ⟨stA2 (hT J hy), by
      rw [blockA_eq]; exact tfld J hy (by simp) (by simp)⟩)
    (fun m => absurd act0 (fun e => (hTP _ m).ne0 (by rw [e]; rfl))) ?_ ?_ ?_
  · rw [nextA_eq']
    exact tfld J hy (by simp [nextOff]) (by simp [nextOff])
  · rw [prevA_eq']
    exact tfld J hy (by simp [prevOff]) (by simp [prevOff])
  · have hc' : c.val < 128 := by
      have := (J.sr.csN)
      obtain ⟨k, -, k128, hk⟩ := this
      exact lt_of_lt_of_le ((hk c).1 hc) k128
    exact node_keep hc' ho fun _ => by omega
  · obtain ⟨E, EQ, w1, w2, w5, w3, w4, w6⟩ := h.eps
    have noE : ∀ e ∈ E, False := fun e he => by
      rcases (w6.2.2.1 e).1 he with k | k
      · exact (kth_kinds k).1 rfl
      · exact (kth_kinds k).2.1 rfl
    have hsb : ∀ y ∈ (KTH).tcbs, bL.mem S2 (stA y) = bL.mem S1 (stA y) ∧ bL.mem S2 (blockA y) = bL.mem S1 (blockA y) :=
      fun y hy => ⟨stA2 (hT J hy), by rw [blockA_eq]; exact tfld J hy (by simp) (by simp)⟩
    refine ⟨E, EQ, fun e he => (noE e he).elim, w2, w5, fun e he => (noE e he).elim, fun y hy hyX hb => ?_,
      w6.agree (fun y hy => Or.inl hy) (fun y hy _ _ => hsb y hy) (fun _ _ _ hy => hy)
        (fun e he => (noE e he).elim) (fun e he => (noE e he).elim) (fun e he => (noE e he).elim)⟩
    rw [(hsb y hy).1] at hb
    rw [(hsb y hy).2]; exact w4 y hy hyX hb
  · rw [show bL.mem S2 (bL.nodeAt S2 (bL.cpu S2) layout.node.CUR_THREAD) = bwv RTb from curW2]
    exact hT' J rtMem1
  · rw [show bL.mem S2 (bL.nodeAt S2 (bL.cpu S2) layout.node.IDLE_THREAD) = bL.idleW S1 from idleW2]
    exact h.idleT

theorem bxi2 : BXI bst (KTH).tcbs (bootCs 1) (KTH).omega (KTH) (KTH).frame (KTH).replies (KTH).scs (KTH).ntfns
    (KTH).scBits (H1).scs S2 := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hSg, hS⟩ : BXI bst (KTH).tcbs (bootCs 1) (KTH).omega (KTH) (KTH).frame (KTH).replies
      (KTH).scs (KTH).ntfns (KTH).scBits (H1).scs S1 := J.sys.ent.bxi
  have hTP := q.tcbs
  have rtT : bwv RTb ∈ (KTH).tcbs := hT' J rtMem1
  have scT : bwv SCb ∈ (KTH).scs := by rw [hSeq J]; exact rsc1
  have scMem : ∀ t ∈ (KTH).tcbs, bL.mem S1 (scA t) ≠ 0#u64 → bL.mem S1 (scA t) ∈ (H1).scs := fun t ht h0 => by
    have := J.sr.rest.scMem t (hT J ht) h0
    exact this
  have act0 : bL.actionW S2 = 0#u64 := actW2
  have rtsc : bL.mem S2 (scA (bwv RTb)) = bwv SCb := (scA2 rtMem1).trans rt_scA1
  have sc0 : (bwv SCb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vSC] at this
    simp at this
  have idT : bL.idleW S1 ∈ (KTH).tcbs := q.idleT
  have B : BoundInv bst (KTH).tcbs (H1).scs S2 := by
    refine ⟨fun t ht h => ?_, fun t ht h => ?_, fun m => ?_, ?_, fun _ => ?_, ?_, fun t ht _ h0 => ?_⟩
    · rw [inqA2 (hT J ht)] at h; rw [scA2 (hT J ht)]; exact hB.q t ht h
    · rw [inqA2 (hT J ht)] at h; rw [scA2 (hT J ht)]; exact hB.r t ht h
    · rw [act0] at m; exact absurd rfl (fun e : (0#u64 : U64) = 0#u64 => (hTP _ m).ne0 (by rfl))
    · rw [idleW2, scA2 (hT J idT)]; exact hB.idle
    · rw [curW2, rtsc]; exact sc0
    · rw [idleW2, stA2 (hT J idT)]; exact hB.idleNB
    · rw [scA2 (hT J ht)] at h0 ⊢; exact scMem t ht h0
  have X : XInv bst (KTH).tcbs (bootCs 1) (KTH).omega (KTH).frame (KTH).replies (KTH).scs (KTH).ntfns
      (KTH).scBits S2 := by
    refine hX.writes hTP writes12 (fun b w hp => ?_) (by rw [cscW2]; exact scT)
      (hX.tn (TmFr.of_writes hTP q.nodes hX.1 writes12 (fun b w tm => ?_))) idleW2
    · have om : b ∈ (KTH).frame → False := fun h => omega_keep J (hSg.sub _ h) w
      rcases hp with ⟨r', hr, e⟩ | ⟨c, hc, e⟩ | ⟨t, ht, e⟩ | ⟨k, hk, rfl⟩
      · rcases e with rfl | rfl | rfl
        · exact om (hX.1.tcbW hr)
        · exact om (hX.1.prevW hr)
        · exact om (hX.1.nextW hr)
      · rcases e with rfl | rfl | rfl | rfl | rfl | rfl
        · exact om (hX.1.fixW c hc).1
        · exact om (hX.1.fixW c hc).2
        · exact om (hX.1.repW c hc)
        · exact om (hX.1.snW c hc)
        · exact om (hX.1.syW c hc)
        · exact om (hX.1.mxW c hc)
      · have ht' := hT J ht
        have key : ∀ K : U64, 552 ≤ K.val → K.val < 4096 → b = wa t K → False := fun K h1 h2 e => by
          rw [e, WitW, fldV ht' h2] at w
          rcases tcbLoc ht' with l | l | l <;> omega
        rcases e with rfl | rfl | rfl | rfl | rfl | rfl
        · exact key _ (by simp) (by simp) rfl
        · exact key _ (by simp) (by simp) rfl
        · exact key _ (by simp) (by simp) (stA_eq t)
        · exact key _ (by simp) (by simp) rfl
        · exact key _ (by simp) (by simp) rfl
        · exact key _ (by simp) (by simp) rfl
      · exact om (hX.1.ntW k hk)
    · rcases tm with ⟨t, ht, K, h1, h2, -, e⟩ | ⟨c, hc, o, ho, e⟩ | ⟨k, hk, -⟩
      · have ht' := hT J ht
        rw [e, WitW, fldV ht' (by omega)] at w
        rcases tcbLoc ht' with l | l | l <;> omega
      · obtain ⟨j, -, k128, hj⟩ := J.sr.csN
        have hc' : c.val < 128 := lt_of_lt_of_le ((hj c).1 hc) k128
        have o' : o.val < 4288 := by omega
        have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := c) (o := o) (by omega) o'
        rw [e, WitW, v] at w
        omega
      · exact (kth_kinds hk).2.1 rfl
  have SC : SCsOK bst (KTH).tcbs (KTH).omega (KTH).frame (KTH).scs (KTH).scBits (H1).scs S2 := by
    have sg : ∀ b ∈ (KTH).frame, bL.mem S2 b = bL.mem S1 b := fun b h => omegaMem J (hSg.sub _ h)
    have hfix : ∀ c ∈ (KTH).scs, bL.mem S2 (maxA c) = bL.mem S1 (maxA c) ∧ bL.mem S2 (headA c) = bL.mem S1 (headA c) ∧
        bL.mem S2 (tailA c) = bL.mem S1 (tailA c) := fun c hc => by
      have hc' : c ∈ (H1).scs := by rw [← hSeq J]; exact hc
      exact ⟨scW_keep hc' (by simp [layout.sc.REFILL_MAX]), scW_keep hc' (by simp [layout.sc.REFILL_HEAD]),
        scW_keep hc' (by simp [layout.sc.REFILL_TAIL])⟩
    have wf : ∀ c ∈ (KTH).scs, RefillsWF bst S1 c ((KTH).scBits c) → RefillsWF bst S2 c ((KTH).scBits c) :=
      fun c hc hW => by
        obtain ⟨f3, f4, f5⟩ := hfix c hc
        exact hW.of_hdr f3 (by rw [show bL.rhead S2 c = bL.mem S2 (headA c) from rfl, f4]; exact hW.head_lt)
          (by rw [show bL.rtail S2 c = bL.mem S2 (tailA c) from rfl, f5]; exact hW.tail_lt)
    refine ⟨hS.sub, hS.ks, hS.ksΩ, fun y hy h0 hne b hb => ?_, fun c hc => (hS.all c hc).of_wf (hfix c hc).1 (wf c hc),
      fun c hc => by rw [show bL.rmax S2 c = bL.rmax S1 c from (hfix c hc).1]; exact hS.act c hc,
      fun c hc h0 => hS.spor c hc (by
        have hc' : c ∈ (H1).scs := by rw [← hSeq J]; exact hc
        have e : bL.mem S2 (sporA c) = bL.mem S1 (sporA c) := scW_keep hc' (by simp [layout.sc.SPORADIC])
        rw [← e]; exact h0), hS.spSg,
      fun c hc h0 => hS.rep c hc (by
        have hc' : c ∈ (H1).scs := by rw [← hSeq J]; exact hc
        have e : bL.mem S2 (scReplyA c) = bL.mem S1 (scReplyA c) := scW_keep hc' (by simp [layout.sc.REPLY])
        rwa [e] at h0), hS.repSg, hS.scKs⟩
    rw [scA2 (hT J hy)] at h0 hne hb
    rw [cscW2] at hne ⊢
    have m := scMem y hy h0
    have z : (KTH).scBits (bwv SCb) = 7 := by
      rw [scBitsEq J rsc1]
      rcases scLoc rsc1 with h | h
      · rw [vSC] at h; omega
      · exact h.2
    rcases scLoc m with h | h
    · have zy : (KTH).scBits (bL.mem S1 (scA y)) = 8 := (scBitsEq J m).trans h.2.2
      unfold InSC at hb
      unfold Outside
      rw [zy] at hb
      rw [z, vSC]
      omega
    · exact absurd h.1 hne
  exact ⟨⟨Q, R, sqi2 J q⟩, B, X, ⟨hSg.sub, hSg.ks, hSg.ksΩ⟩, SC⟩

/-- `SysL` and `SymL` at the witness (A64 P1's `SysL.dfN`: no liveness word is written). -/
theorem sys2 : SysL bst (KTH) (bootCs 1) (OS1) (IB : U64).val ((IB : U64).val + 1 * 8192) S2 ∧
    SymL bst (KTH) (bootCs 1) S2 := by
  have bx := J.sys.ent.bxi
  obtain ⟨⟨Q, R, q⟩, -⟩ := bx
  have cs128 : ∀ c ∈ bootCs 1, c.val < 128 := fun c hc => by
    obtain ⟨k, -, k128, hk⟩ := J.sr.csN
    exact lt_of_lt_of_le ((hk c).1 hc) k128
  have l : LvF bst (KTH).tcbs (bootCs 1) (KTH).replies (KTH).scs (KTH).ntfns LvX.none S1 S2 := by
    refine ⟨rfl, rfl, idleW2, fun c hc => ?_, fun y hy K hK _ => ?_, fun c hc o ho _ => ?_,
      fun k hk => ?_, fun p hp => ?_⟩
    · rw [nodeAt21]
      exact node_keep (cs128 c hc) (by simp [layout.node.DEBUG_TCBS])
        fun _ => by simp [layout.node.DEBUG_TCBS]
    · refine tfld J hy ?_ hK.lt.1
      unfold LvO at hK; omega
    · have hc' : c ∈ (H1).scs := by rw [← hSeq J]; exact hc
      exact scW_keep hc' (by unfold LvSO at ho; omega)
    · exact ((kth_kinds hk).2.1 rfl).elim
    · exact ((kth_kinds hp).2.2 rfl).elim
  have w' : WritesIn bst S1 S2 (fun b => DfW bst (KTH).tcbs (bootCs 1) (KTH).frame (KTH).scBits ∅ S1 b ∨ False) := by
    refine writes12.mono fun b w => Or.inl (Or.inl ?_)
    have node : ∀ o : U64, o.val < 4288 → o.val ≠ 88 → b.val = (bL.nodeAt S1 0#u64 o).val →
        K8.KW bst (KTH).tcbs (bootCs 1) (KTH).frame ∅ (KTH).scBits ∅ S1 b := fun o h1 h2 e =>
      Or.inr (Or.inl ⟨0#u64, q.cur, o, h1, h2, UScalar.eq_of_val_eq e⟩)
    have v : ∀ o : U64, o.val < 4288 → (bL.nodeAt S1 0#u64 o).val = KBn + 223488 + o.val := fun o ho => by
      rw [nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (by simp) ho]; simp
    rcases w with w | w | w | ⟨w1, w2⟩
    · exact node 0#u64 (by simp) (by simp) (by rw [v _ (by simp), w]; simp)
    · exact node 16#u64 (by simp) (by simp) (by rw [v _ (by simp), w]; simp)
    · exact node 24#u64 (by simp) (by simp) (by rw [v _ (by simp), w]; simp)
    · have hk : (bwv (b.val - RTb)).val = b.val - RTb := bwv_val (by omega)
      refine Or.inl ⟨bwv RTb, hT' J rtMem1, bwv (b.val - RTb), by omega, by omega, by omega,
        ⟨by omega, by omega, by omega, by omega⟩, UScalar.eq_of_val_eq ?_⟩
      rw [fldV rtMem1 (by omega), vRT, hk]
      omega
  have d : DFB bst (KTH) (bootCs 1) (bL.curW S1) ∅ (fun _ => False) S1 S2 :=
    ⟨w', l.mono ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim⟩⟩
  exact SysL.dfN J.sys.ent.heap J.sys.ent.os J.sys.ent.bxi.blk (fun _ h => h.elim) (fun _ _ _ _ _ h => h)
    J.sys.sysl J.symL d l





theorem wstep : WritesIn bst S1 S2 (SchedStepNWA (st := bst) ∅ ∅ ∅ (ZR) M1 σ1 S1) := by
  refine writes12.mono fun b w => Or.inl ?_
  have ks : (b.val = KBn + 223488 ∨ b.val = KBn + 223504 ∨ b.val = KBn + 223512) →
      SchedStepWA (st := bst) (ZR) M1 σ1 S1 b := fun h =>
    Or.inl (Or.inr (Or.inl (by unfold SKsA; rw [ksb1, kbv]; omega)))
  rcases w with w | w | w | ⟨w1, w2⟩
  · exact ks (Or.inl w)
  · exact ks (Or.inr (Or.inl w))
  · exact ks (Or.inr (Or.inr w))
  · have rt : bwv RTb ∈ (ZR).T := rtMem1
    refine Or.inr ⟨bwv RTb, rt, by rw [vRT]; omega, by rw [vRT]; omega, fun e => ?_, fun e => ?_⟩
    · have := congrArg UScalar.val e
      rw [fldV rtMem1 (by simp), vRT] at this
      simp at this; omega
    · unfold runVcpuA at e
      have := congrArg UScalar.val e
      rw [fldV rtMem1 (by simp), vRT] at this
      simp at this; omega

theorem osk2 : OSKeep bst OS1 S1 S2 := J.toJStage3A.osKeep_stepNA (wstep J)

theorem j72 : J7A bst (J7R2A bst (w1Ar ar) n) (ZR) KTH OS1 S2 σ2 M1 := by
  have hk : bL.ksb S2 = bL.ksb S1 := rfl
  have bx := bxi2 (c0 := c0) J
  have hΩ : ∀ b, WitW b → b ∉ (KTH).omega := fun b w hb => omega_keep J hb w
  have hAs : ∀ b, WitW b → ¬ AsW (bL.ksb S1) b := fun b w h => by
    obtain ⟨o, o1, o2, -, e⟩ := h
    have ev : b.val = KBn + o.val := by
      rw [e, wa_valm, ksb1, kbv]; exact Nat.mod_eq_of_lt (by omega)
    unfold WitW at w
    omega
  have hAt : ∀ j, bL.mem S2 (wa (bL.ksb S2) (AtOff j)) = bL.mem S1 (wa (bL.ksb S1) (AtOff j)) := fun j => by
    have v := AtOff.v j
    refine ks_keep (Or.inr (Or.inl ?_))
    have e : (wa (bL.ksb S2) (AtOff j)).val = KBn + (AtOff j).val := by
      rw [wa_valm, ksb2, kbv]; exact Nat.mod_eq_of_lt (by omega)
    omega
  exact J7A_keepStepA (Z := ZR) (σ' := σ2) J.j7 writes12 hk hΩ hAs hAt (osk2 J) (sys2 J)
    bx.blk

theorem sr2 : SchedSRA bst ZW M1 (w1SchedScCoreA IB) S2 σ2 := by
  have R := J.sr
  have h := R.sch
  have TT : (ZR).T = (H1).tcbs := rfl
  have tT : ∀ t ∈ (ZW).T, t ∈ (H1).tcbs := fun t ht => ht
  have cT : ∀ c ∈ (ZW).C, c ∈ (H1).scs := fun c hc => hc
  have cs128 : ∀ c ∈ (ZW).Cs, c.val < 128 := fun c hc => by
    obtain ⟨k, -, k128, hk⟩ := R.csN
    exact lt_of_lt_of_le ((hk c).1 hc) k128
  have cz : ∀ c : U64, c.val = 0 → c = 0#u64 := fun c e => UScalar.eq_of_val_eq (by simp [e])
  have nk : ∀ c ∈ (ZW).Cs, ∀ o : U64, o.val < 4288 → (c.val = 0 → o.val ≠ 0 ∧ o.val ≠ 16 ∧ o.val ≠ 24) →
      bL.mem S2 (bL.nodeAt S2 c o) = bL.mem S1 (bL.nodeAt S1 c o) := fun c hc o ho h => by
    rw [nodeAt21]; exact node_keep (cs128 c hc) ho h
  have cpuK : ∀ o : U64, o.val < 4288 → o.val ≠ 0 → o.val ≠ 16 → o.val ≠ 24 →
      bL.mem S2 (bL.nodeAt S2 (bL.cpu S2) o) = bL.mem S1 (bL.nodeAt S1 (bL.cpu S1) o) := fun o ho h1 h2 h3 =>
    nk 0#u64 h.cpuCs o ho fun _ => ⟨h1, h2, h3⟩
  have scK : ∀ c ∈ (ZW).C, ∀ o : U64, o.val < 128 → bL.mem S2 (wa c o) = bL.mem S1 (wa c o) :=
    fun c hc o ho => scW_keep (cT c hc) ho
  have sck : ∀ p y k, (σ2).kheap p = some (.schedContext y k) ↔ (σ1).kheap p = some (.schedContext y k) :=
    fun p y k => kh_obj (fun _ e => by cases e)
  have scKh : ∀ c ∈ (ZW).C, (σ2).kheap (scNameA M1 c) = (σ1).kheap (scNameA M1 c) := fun c hc => by
    obtain ⟨y, k, e⟩ := R.scr.sc c hc
    rw [e.1]
    exact (sck _ _ _).2 e.1
  have rq2 : (σ2).readyQueues = (σ1).readyQueues := rfl
  have rl2 : (σ2).releaseQueue = [] := rfl
  have rtsc : (σ2).curSc = specPtr (bwv SCb) := rfl
  have scT : bwv SCb ∈ (ZW).C := rsc1
  have sn : scRenA M1 (bwv SCb) = specPtr (bwv SCb) := w1Ren_SC layA lay1
  have rtT : bwv RTb ∈ (ZW).T := rtMem1
  have sch : SchedRelNoStA (L := bL) (ZW).T (ZW).C (ZW).Cs (ZW).curOf (ZW).curScOf S2 σ2 M1 := by
    refine
      { core := h.core
        cpuCs := h.cpuCs
        curOfW := fun c hc => ?_
        curScOfW := fun c hc => ?_
        cur := ?_
        csc := ?_
        idle := ?_
        idleOf := fun c hc => ?_
        idleScOf := fun c hc => ?_
        act := ?_
        time := ?_
        aff := fun t ht => ?_
        affT := h.affT
        tcb := fun t ht => ?_
        sc := fun c hc => ?_
        scOff := h.scOff }
    · by_cases e : c.val = 0
      · obtain rfl := cz c e
        rw [nodeAt21]
        show (ZW).curOf 0 = _
        exact curOf0.trans (congrArg specPtr curW2.symm)
      · rw [nk c hc _ (by simp [layout.node.CUR_THREAD]) fun h => absurd h e]
        exact (curOfNe e).trans (h.curOfW c hc)
    · by_cases e : c.val = 0
      · obtain rfl := cz c e
        rw [nodeAt21]
        show (ZW).curScOf 0 = _
        refine curScOf0.trans ?_
        rw [show bL.mem S2 (bL.nodeAt S1 0#u64 layout.node.CUR_SC) = bwv SCb from cscW2]
        exact sn.symm
      · rw [nk c hc _ (by simp [layout.node.CUR_SC]) fun h => absurd h e]
        exact (curScOfNe e).trans (h.curScOfW c hc)
    · exact curOf0
    · exact curScOf0
    · rw [idleW2]; exact h.idle
    · rw [nk c hc _ (by simp [layout.node.IDLE_THREAD]) fun _ => by simp [layout.node.IDLE_THREAD]]
      exact h.idleOf c hc
    · rw [nk c hc _ (by simp [layout.node.IDLE_SC]) fun _ => by simp [layout.node.IDLE_SC]]
      exact h.idleScOf c hc
    · rw [actW2]; rfl
    · have e : bL.curTime S2 = bL.curTime S1 :=
        cpuK _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
          (by simp [layout.node.CUR_TIME])
      rw [e]; exact h.time
    · rw [affA2 (tT t ht)]; exact h.aff t ht
    · obtain ⟨x, hx, e⟩ := h.tcb t ht
      obtain ⟨y, hy, c⟩ := kh_fwd hx
      refine ⟨y, hy, ?_⟩
      rw [scA2 (tT t ht), ← e]
      rcases c with rfl | ⟨rfl, rfl⟩ <;> rfl
    · obtain ⟨y, k, e, f⟩ := h.sc c hc
      refine ⟨y, k, (sck _ _ _).2 e, ?_⟩
      rw [scK c hc _ (by simp)]; exact f
  have rest : SchedRestA (L := bL) ZW S2 σ2 M1 := by
    have T := R.rest
    refine
      { rq := T.rq
        rqDom := T.rqDom
        rel := T.rel
        consumed := ?_
        repr := ?_
        curDom := ⟨T.curDom.1, ?_⟩
        domTime := ?_
        prio := fun t ht => ?_
        scMem := fun t ht h0 => ?_
        refillMax := fun c hc => ?_ }
    · rw [cpuK _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
        (by simp [layout.node.CONSUMED])]
      exact T.consumed
    · rw [cpuK _ (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])
        (by simp [layout.node.REPROGRAM])]
      exact T.repr
    · rw [show bL.ksb S2 = KB from rfl, ksw_keep (by simp)]; exact T.curDom.2
    · rw [show bL.ksb S2 = KB from rfl, ksw_keep (by simp)]; exact T.domTime
    · obtain ⟨x, hx, d, dm, p⟩ := T.prio t ht
      obtain ⟨y, hy, c⟩ := kh_fwd hx
      have e : bL.mem S2 (domA t) = bL.mem S1 (domA t) := fld_hi (tT t ht) (by simp) (by simp)
      refine ⟨y, hy, ?_, e.trans dm, ?_⟩
      · rcases c with rfl | ⟨rfl, rfl⟩ <;> exact d
      · rw [prioA2 (tT t ht), p]
        rcases c with rfl | ⟨rfl, rfl⟩ <;> rfl
    · rw [scA2 (tT t ht)] at h0 ⊢; exact T.scMem t ht h0
    · obtain ⟨y, k, e, f⟩ := T.refillMax c hc
      refine ⟨y, k, (sck _ _ _).2 e, ?_⟩
      rw [scK c hc _ (by simp)]; exact f
  have scr : ScStateRelA bst (ZW).C M1 S2 σ2 := by
    refine R.scr.frameW writes12 (fun b w f => ?_) scKh
    obtain ⟨c, hc, x, k, e, o1, o2⟩ := f
    have z : k + Fl4SpecA64.minSchedContextBits ≤ (H1).scBits c := by
      rw [← scBitsEq J (cT c hc)]; exact (J.scSize c hc x k e).1
    unfold WitW at w
    rcases scLoc (cT c hc) with l | l
    · have : 2 ^ (k + Fl4SpecA64.minSchedContextBits) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have : 2 ^ (k + Fl4SpecA64.minSchedContextBits) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [l.1, vSC] at o1 o2
      omega
  obtain ⟨⟨Q, Rq, q⟩, -⟩ := bxi2 (c0 := c0) J
  have q0 : SchedQueuesInv bst (KTH).tcbs (bootCs 1) (KTH).omega (KTH) S1 (ZW).Q (ZW).R := by
    obtain ⟨⟨Q', R', q'⟩, -⟩ := J.sys.ent.bxi
    exact SchedQueuesInv.reCoreA q' (by rw [J.tcbs]; exact R.core)
  have core : SchedCoreA bst (ZW).T (ZW).Cs S2 (ZW).Q (ZW).R := by
    have c := (sqi2 (c0 := c0) J q0).toCoreA
    rw [J.tcbs] at c
    exact c
  have run : RunQA σ2 := by
    refine ⟨fun d p t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨x, hx, e⟩ := R.run.1 d p t ht
      obtain ⟨y, hy, c⟩ := kh_fwd hx
      refine ⟨y, hy, ?_⟩
      rcases c with rfl | ⟨rfl, rfl⟩ <;> exact e
    · rw [rl2] at ht; cases ht
  have inv : ScInvA M1 σ2 := by
    have I := R.inv
    refine
      { refills := fun p y k hy => I.refills p y k ((sck _ _ _).1 hy)
        rr := fun p y k hy => I.rr p y k ((sck _ _ _).1 hy)
        ntfnIdle := fun p x hx => I.ntfnIdle p x ((kh_obj (fun _ e => by cases e)).1 hx)
        ntfnIdleOf := fun p x hx => I.ntfnIdleOf p x ((kh_obj (fun _ e => by cases e)).1 hx)
        relSc := fun u hu => by rw [rl2] at hu; cases hu
        sorted := by rw [rl2]; exact List.Pairwise.nil
        back := fun u x p hx hs => ?_
        tcbScNotIdle := fun u x p hx hs => ?_ }
    · obtain ⟨x0, h0, c⟩ := kh_back hx
      have hs0 : x0.tcbSchedContext = some p := by rcases c with rfl | ⟨rfl, rfl⟩ <;> exact hs
      obtain ⟨y, k, e, f⟩ := I.back u x0 p h0 hs0
      exact ⟨y, k, (sck _ _ _).2 e, f⟩
    · obtain ⟨x0, h0, c⟩ := kh_back hx
      have hs0 : x0.tcbSchedContext = some p := by rcases c with rfl | ⟨rfl, rfl⟩ <;> exact hs
      exact I.tcbScNotIdle u x0 p h0 hs0
  have rd : RdA σ2 := by
    intro u x hx hc x' scp y k h1 h2 h3 h4 h5
    obtain ⟨x0, h0, c⟩ := kh_back hx
    have hc0 : inClassRSc x0.tcbState x0.tcbFault := by rcases c with rfl | ⟨rfl, rfl⟩ <;> exact hc
    obtain ⟨x1, g0, c'⟩ := kh_back h1
    have hs0 : x1.tcbSchedContext = some scp := by rcases c' with rfl | ⟨rfl, rfl⟩ <;> exact h2
    exact J.sr.rd u x0 h0 hc0 x1 scp y k g0 hs0 ((sck _ _ _).1 h3) h4 (by
      change u ∉ ([] : List _)
      exact List.not_mem_nil)
  refine ⟨⟨sch, rest, scr, R.scp.of_kheap scKh, R.thT, R.place, R.csN, R.ksFit, ?_, core, ?_, run, ?_, ?_, inv,
    fun c hc => ?_, fun c hc => ?_⟩, rd⟩
  · rw [curW2]; exact rtT
  · rw [curW2, affA2 rtMem1, rt_affA1]; rfl
  · intro u hu; cases hu
  · change bL.cscW S2 ∈ _
    rw [cscW2]; exact scT
  · unfold scCoreA
    rw [scK c hc _ (by simp [layout.sc.CORE])]
    exact R.scCore c hc
  · by_cases e : c.val = 0
    · obtain rfl := cz c e
      rw [nodeAt21, show bL.mem S2 (bL.nodeAt S1 0#u64 layout.node.CUR_SC) = bwv SCb from cscW2]
      exact scT
    · rw [nk c hc _ (by simp [layout.node.CUR_SC]) fun h => absurd h e]
      exact R.cscAll c hc


/-- The root TCB's words after `schedule`: `witRtW`, and the VCPU binding `vb`. -/
def richRtW (c0 : WitMsg) (o : Nat) : U64 := if o = 3664 then bwv VBn else witRtW c0 o

omit J in
theorem wit_rtWords : TcbWordsA (bL.mem S2) (bwv RTb) (richRtW c0) := by
  intro x o ho _ hx
  rw [vRT] at hx
  unfold richRtW
  by_cases h3 : o = 3664
  · subst h3
    have hw : ¬ WitW x := by unfold WitW; omega
    have e : x = wa (bwv RTb) 3664#u64 := UScalar.eq_of_val_eq (by
      rw [wa_valm, vRT, show (3664#u64).val = 3664 from rfl]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [if_pos rfl, mem2 hw, e]
    exact rich_rt_bind (kb := KB) (ib := IB) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (nc := 1) (by norm_num)
  · by_cases hal : Aligned x
    swap
    · have hn : ¬ x.val % 8 = 0 := hal
      refine (BS.m_un _ hal).trans ?_
      rw [if_neg h3]
      unfold witRtW
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact (rtW_un (by omega)).symm
    have h1 : richFM 1 (w1M KB IB 1 r now mt sl uw) x = rtW IB o :=
      (richMem hal).symm.trans ((richMem_old (kb := KB) (ib := IB) (nc := 1) (r := r) (now := now) (mt := mt)
        (sl := sl) (uw := uw) (b := x) (by norm_num) (Or.inr ⟨by omega, by omega, by omega, by omega, by omega⟩)).trans
        ((w1S_m hal).trans (w1M_rt lay1 ho hx)))
    rw [richWS_m hal]
    unfold witM witRtW
    rw [if_neg h3, if_neg (by omega), if_neg (by omega), if_neg (by omega), h1]
    have e : ∀ k : Nat, (x.val = RTb + k) = (o = k) := fun k => propext (by omega)
    simp only [e]

omit J in
theorem wit_rtRegs (q : Fl4SpecA64.Register) :
    (richRtW c0 (256 + 8 * (regIdxA q).val)).bv = (witTcbRA c0).tcbArch.tcbContext.userRegs q := by
  cases q <;> rfl

omit J in
theorem rtAddr : TcbAddr (bwv RTb) := w1_tcbPlaced (kb := KB) (ib := IB) (nc := 1) lay1 _ rtMem1

omit J in
/-- Every TCB's endpoint and notification relations at the witness. -/
theorem wit_tcbs : ∀ t ∈ (H1).tcbs, ∃ x, (σ2).kheap (specPtr t) = some (.tcb x) ∧
    TcbRelE ∅ (bL.mem S2) t x ∧ TcbRel1 (bL.mem S2) t x := by
  intro t ht
  rcases rich_T3 lay1 layA ht with ⟨hw, hle⟩ | rfl | rfl
  · rcases w1T lay1 hw with h | rfl
    · obtain ⟨c, hc, W⟩ := w1_wordsA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 h
      obtain ⟨c', hc', rfl⟩ := bootT_of layA h
      have e : (σ2).kheap (specPtr (idleTA IB c')) =
          some (.tcb (idleTcbA (scRenA (bootMA IB 1) (idleSA IB c')))) :=
        ((Function.update_of_ne (idle_ne_rtA layA lay1 hc') _ _).trans (richK_idleT hc')).trans
          (w1KA_idle layA lay1 hc')
      have W2 : TcbWordsA (bL.mem S2) (idleTA IB c') (tcbW IB c) := fun x o ho h' hx => by
        refine (mem2 fun w => ?_).trans (((richMem_lo (by norm_num) (b := x) (by omega)).trans (W x o ho h' hx)))
        unfold WitW at w
        rcases w1H_tcbs lay1 hw with ⟨k, hk, ek⟩ | ek
        · rw [ibv] at ek; omega
        · have := idleTA_val' layA hc'
          rw [ibv] at this; omega
      exact ⟨_, e, idle_relsA _ (w1_tcbPlaced (kb := KB) (ib := IB) (nc := 1) lay1 _ hw) W2⟩
    · rw [vRT] at hle; omega
  · exact ⟨_, kh_rt, tcbRels_of_wordsA rtAddr wit_rtWords rfl (Or.inl rfl) wit_rtRegs rfl rfl rfl rfl rfl⟩
  · have ne : specPtr (bwv TVn) ≠ specPtr (bwv RTb) := fun e => by
      have := congrArg UScalar.val (specPtr_inj e); rw [vTV, vRT] at this; omega
    have ag : Agree (bL.mem S1) (bL.mem S2) (TF (bwv TVn)) := fun a _ hTF => by
      refine mem2 fun w => ?_
      obtain ⟨h1, h2⟩ := hTF
      rw [vTV] at h1 h2
      unfold TOffN at h2
      unfold WitW at w
      omega
    refine ⟨tcbVmA, (Function.update_of_ne ne _ _).trans richK_tv, ?_, ?_⟩
    · exact (tv_TcbRelE (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)).frame tvAddr ag
    · have nrt : (bwv TVn).val = RTb → (0 : Nat) = 1 := fun e => by rw [vTV] at e; omega
      have fk : ∀ K : U64, K.val < 4096 → bL.mem S2 (wa (bwv TVn) K) = bL.mem S1 (wa (bwv TVn) K) := fun K hK =>
        fld_keep ht hK (fun e => by rw [vTV] at e; omega)
      exact (tv_TcbRel1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)).frame
        ⟨by rw [stA_eq]; exact fk _ (by simp), by rw [tBlockA_eq]; exact fk _ (by simp),
         by rw [badgeRegA_eq]; exact fk _ (by simp), by rw [prioA_eq']; exact fk _ (by simp)⟩

/-! ## The record -/



theorem wit_stage3A : JStage3A bst (fun _ _ => True) ZW KTH OS1 w1U (H1).scs
    PPw richTbS richLvS (IB : U64).val ((IB : U64).val + 1 * 8192)
    ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) 1 (J5A bst) (J7A bst (J7R2A bst (w1Ar ar) n)) S2 a σ2 M1 := by
  have tT : ∀ t ∈ (ZR).T, t ∈ (H1).tcbs := fun t ht => ht
  have cT : ∀ c ∈ (ZR).C, c ∈ (H1).scs := fun c hc => hc
  have sck : ∀ p y k, (σ2).kheap p = some (.schedContext y k) ↔ (σ1).kheap p = some (.schedContext y k) :=
    fun p y k => kh_obj (fun _ e => by cases e)
  have tk : ∀ t ∈ (ZR).T, ∀ K : U64, 552 ≤ K.val → K.val < 4096 →
      bL.mem S2 (wa t K) = bL.mem S1 (wa t K) := fun t ht K h1 h2 => fld_hi (tT t ht) h2 h1
  have hcurOf : ∀ k, k ≠ (M1).curCore → (ZW).curOf k = (ZR).curOf k := fun k hk => curOfNe hk
  have userOK : Fl4ProofsA64.P1.UserOK bst (KTH).tcbs (ZR).Cs (KTH).omega (KTH) w1U S2 := fun b hb =>
    let ⟨o, h⟩ := J.sys.ent.user b hb
    ⟨o.ksb rfl, h⟩
  have ep : EpStateRel (ZR).T ∅ ∅ w1BfA (bL.mem S2) σ2 := by
    refine ⟨fun e h => absurd h (Set.notMem_empty _), fun e h => absurd h (Set.notMem_empty _), fun t ht => ?_,
      fun bp h k hk => ?_⟩
    · obtain ⟨x, hx, e, -⟩ := wit_tcbs (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) t (tT t ht)
      exact ⟨x, hx, e⟩
    · have B := J.ep.buf bp h k hk
      change bp ∈ ({(bwv IPb, specPtr (bwv IPb))} : Set (U64 × Fl4SpecA64.Word)) at h
      rw [Set.mem_singleton_iff] at h
      have e : bL.mem S2 (bufW bp.1 k) = bL.mem S1 (bufW bp.1 k) := by
        refine ks_keep (Or.inr (Or.inl ?_))
        rw [h, bufW_ipb hk]
        omega
      rw [e]; exact B
  have ntfn : NtfnStateRel ∅ (ZR).T (bL.mem S2) σ2 := by
    refine ⟨fun e h => absurd h (Set.notMem_empty _), fun t ht => ?_⟩
    obtain ⟨x, hx, -, e⟩ := wit_tcbs (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) t (tT t ht)
    exact ⟨x, hx, e⟩
  have reply : ReplyStackRelA (bL.mem S2) ∅ (ZR).C σ2 (scNameA M1) (fun _ => []) := by
    refine ⟨fun c hc => ?_, fun _ _ _ _ _ h => absurd h List.not_mem_nil, fun _ h => absurd h (Set.notMem_empty _),
      fun _ h => absurd h (Set.notMem_empty _)⟩
    obtain ⟨⟨x, k, e, f⟩, -⟩ := J.reply.stackRel c hc
    exact ⟨⟨x, k, (sck _ _ _).2 e, f⟩, fun _ h => absurd h List.not_mem_nil, List.nodup_nil,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have bufCover : BufCover bst (ZR).T w1BfA S2 σ2 := by
    refine Fl4ProofsA64.P3.BufCover.frameK J.bufCover (fun t ht => tk t ht _ (by simp) (by simp)) (fun t ht => ?_) (fun t ht => ?_)
      (fun p x hx => ?_)
    · have e : sbWordA t = slotIdx t layout.tcb.SLOT_BUFFER := by
        have z : layout.cte.SIZE = 32#u64 := by simp [layout.cte.SIZE]
        unfold sbWordA slotIdx; rw [z]
      have hy : IsSlotA (ZR).th (sbWordA t) := by
        rw [e]; exact isSlot_tcbA ((J.sr.thT t).2 ht) (by simp [layout.tcb.SLOT_BUFFER])
      have o := osk2 (c0 := c0) J _ (J.j5.2.1 _ hy)
      unfold capA; rw [o.1, o.2.1]
    · obtain ⟨x, hx, -⟩ := J.ep.tcb t ht
      exact ⟨x, hx⟩
    · obtain ⟨y, hy, c⟩ := kh_fwd hx
      refine ⟨y, hy, ?_⟩
      rcases c with rfl | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have bufAl : UtBufAlA (ZR).T σ2 := fun t ht y hy => by
    obtain ⟨x, hx, c⟩ := kh_back hy
    have := J.bufAl t ht x hx
    rcases c with rfl | ⟨rfl, rfl⟩ <;> exact this
  have idle : IdleNoFaultA M1 σ2 := fun c hc => by
    obtain ⟨x, hx, f⟩ := J.idleNoFault c hc
    obtain ⟨y, hy, d⟩ := kh_fwd hx
    refine ⟨y, hy, ?_⟩
    rcases d with rfl | ⟨rfl, rfl⟩ <;> exact f
  have mcp : McpRelA (ZR).T M1 (bL.mem S2) σ2 :=
    J.mcp.congrA (fun t ht => ⟨tk t ht _ (by simp) (by simp), tk t ht _ (by simp) (by simp)⟩)
      (fun t ht x hx => by
        obtain ⟨y, hy, d⟩ := kh_fwd hx
        refine ⟨y, hy, ?_⟩
        rcases d with rfl | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩)
  have yr : YieldRelA (ZR).T (ZR).C M1 (bL.mem S2) σ2 := by
    have ye : ∀ t ∈ (ZR).T, bL.mem S2 (yieldA t) = bL.mem S1 (yieldA t) := fun t ht =>
      tk t ht _ (by simp) (by simp)
    refine ⟨fun t ht => ?_, fun t ht h => ?_, fun c hc y k h p hp => ?_⟩
    · obtain ⟨x, hx, f⟩ := J.yieldRel.tcb t ht
      obtain ⟨y, hy, d⟩ := kh_fwd hx
      refine ⟨y, hy, ?_⟩
      rw [ye t ht]
      rcases d with rfl | ⟨rfl, rfl⟩ <;> exact f
    · rw [ye t ht] at h ⊢
      obtain ⟨m, y, k, e, f⟩ := J.yieldRel.toSc t ht h
      exact ⟨m, y, k, (sck _ _ _).2 e, f⟩
    · obtain ⟨t, ht, e, f⟩ := J.yieldRel.frm c hc y k ((sck _ _ _).1 h) p hp
      exact ⟨t, ht, e, (ye t ht).trans f⟩
  have I := J.sinv
  have rq0 : ∀ d p, (σ2).readyQueues d p = [] := fun _ _ => rfl
  have rl0 : (σ2).releaseQueue = [] := rfl
  have sinv : SInvXA σ2 M1 1 := by
    refine
      { mc := I.mc
        view := I.view
        curTcb := ⟨_, kh_rt⟩
        idleTcb := ?_
        onlyIdle := fun t x h e => ?_
        idleSc := ?_
        curSc := ⟨_, _, (sck _ _ _).2 (rich_sc_k layA layK lay1)⟩
        ctQ := fun _ d p h => by rw [rq0] at h; cases h
        idleQ := fun d p c _ h => by rw [rq0] at h; cases h
        rq := fun d p t h => by rw [rq0] at h; cases h
        rls := fun t h => by rw [rl0] at h; cases h
        rpos := fun p y k h => I.rpos p y k ((sck _ _ _).1 h)
        irqN := ?_
        zc := fun t x hx e hr => by rw [rl0] at hr; cases hr
        rlsRun := fun t h => by rw [rl0] at h; cases h
        curScReady := fun hne => absurd rfl hne
        faultSt := fun t x h hf => by
          obtain ⟨x0, h0, d⟩ := kh_back h
          rcases d with rfl | ⟨rfl, rfl⟩
          · exact I.faultSt _ _ h0 hf
          · exact I.faultSt t rootTcbBA h0 hf }
    · obtain ⟨x, hx, e⟩ := I.idleTcb
      obtain ⟨y, hy, d⟩ := kh_fwd hx
      refine ⟨y, hy, ?_⟩
      rcases d with rfl | ⟨rfl, rfl⟩ <;> exact e
    · obtain ⟨x0, h0, d⟩ := kh_back h
      refine I.onlyIdle t x0 h0 ?_
      rcases d with rfl | ⟨rfl, rfl⟩
      · exact e
      · cases e
    · obtain ⟨x, y, k, hx, e1, e2, e3⟩ := I.idleSc
      obtain ⟨x', hx', d⟩ := kh_fwd hx
      refine ⟨x', y, k, hx', ?_, (sck _ _ _).2 e2, e3⟩
      rcases d with rfl | ⟨rfl, rfl⟩ <;> exact e1
    · exact SpecIrqA.of_eq (SpecIrqA.updTcbA (x' := witTcbRA c0) I.irqN richK_rt rfl) rfl rfl
  have sidle : SIdleA σ2 M1 1 := by
    have D := J.sidle
    have ik : ∀ c < 1, (σ2).kheap ((M1).idleThreadOf c) = (σ1).kheap ((M1).idleThreadOf c) := fun c hc =>
      Function.update_of_ne (idle_ne_rtA layA lay1 hc) _ _
    refine
      { f3 := fun c hc => by rw [ik c hc]; exact D.f3 c hc
        f4 := fun y k h => D.f4 y k ((sck _ _ _).1 h)
        f5 := fun p y k h e => D.f5 p y k ((sck _ _ _).1 h) e
        f6 := D.f6.of_eq capAt_eq
        f7 := fun y k h => D.f7 y k ((sck _ _ _).1 h)
        idleSlot := fun c hc => (idleVtSameA (ik c hc) (D.idleSlot c hc) (D.idleBound c hc)).1
        idleBound := fun c hc => (idleVtSameA (ik c hc) (D.idleSlot c hc) (D.idleBound c hc)).2 }
  have runVcpu : RunVcpuInv bst (ZR).T S2 := fun t ht h => by
    have e : bL.mem S2 (runVcpuA t) = bL.mem S1 (runVcpuA t) := tk t ht _ (by simp) (by simp)
    rw [stA2 (tT t ht)]
    rw [e] at h
    exact J.runVcpu t ht h
  have blkQ : BlkQueuedA (ZR).T ∅ ∅ (bL.mem S2) σ2 := by
    refine ⟨fun t ht x hx e he => ?_, fun t ht x hx p he => ?_⟩
    · obtain ⟨x0, h0, d⟩ := kh_back hx
      have he0 : Fl4SpecA64.epBlocked x0.tcbState = some e := by
        rcases d with rfl | ⟨rfl, rfl⟩
        · exact he
        · cases he
      exact absurd (J.blkQ.ep t ht x0 h0 e he0).1 (Set.notMem_empty _)
    · obtain ⟨x0, h0, d⟩ := kh_back hx
      have he0 : x0.tcbState = .blockedOnNotification p := by
        rcases d with rfl | ⟨rfl, rfl⟩
        · exact he
        · cases he
      exact absurd (J.blkQ.ntfn t ht x0 h0 p he0).1 (Set.notMem_empty _)
  have act : ∀ p, ScActiveAtA σ1 p → ScActiveAtA σ2 p := fun p ⟨y, k, e, f⟩ => ⟨y, k, (sck _ _ _).2 e, f⟩
  have schedValid : SchedValidA σ2 := by
    refine ⟨fun d p t h => (by rw [rq0] at h; cases h), fun _ _ => ?_, fun t x c hx hb hs => ?_,
      fun t h => (by rw [rl0] at h; cases h)⟩
    · exact ⟨⟨witTcbRA c0, specPtr (bwv SCb), kh_rt, rfl, _, _, (sck _ _ _).2 (rich_sc_k layA layK lay1), rfl⟩,
        by rw [rl0]; exact List.not_mem_nil⟩
    · obtain ⟨x0, h0, d⟩ := kh_back hx
      rcases d with rfl | ⟨rfl, rfl⟩
      · exact act _ (J.schedValid.blk t x c h0 hb hs)
      · simp [BlockedTsA, witTcbRA, rootTcbBA, rootTcbA] at hb
  have h := stage3_curA (Z := ZR)
    (f := Function.update (ZR).curOf 0 (specPtr (bwv RTb)))
    (g := Function.update (ZR).curScOf 0 (specPtr (bwv SCb))) (s' := S2) (σ' := σ2) J.toJStage3A
    (wstep (c0 := c0) J) specSched ssz qkeep rfl hcurOf (bxi2 (c0 := c0) J) (sys2 (c0 := c0) J).1 (sys2 (c0 := c0) J).2 userOK (j72 (c0 := c0) J)
    (sr2 J) ep ntfn reply bufCover bufAl idle mcp yr sinv sidle runVcpu blkQ schedValid
  unfold richWZA
  exact h

theorem wit_syscallA_of (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) : JSyscallA bst (fun _ _ => True) ZW KTH OS1 w1U (H1).scs
    PPw richTbS richLvS (IB : U64).val ((IB : U64).val + 1 * 8192)
    ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) 1 (J5A bst) (J7A bst (J7R2A bst (w1Ar ar) n)) S2 a σ2 M1 := by
  have sck : ∀ p y k, (σ2).kheap p = some (.schedContext y k) ↔ (σ1).kheap p = some (.schedContext y k) :=
    fun p y k => kh_obj (fun _ e => by cases e)
  have rsc : ∀ y k, (σ2).kheap (σ2).curSc = some (.schedContext y k) → y = rootScA now sl := fun y k h => by
    have h' : (σ1).kheap (specPtr (bwv SCb)) = some (.schedContext y k) := (sck _ _ _).1 h
    have e : (σ1).kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA now sl) 0) := (rich_sc_k layA layK lay1)
    rw [e] at h'
    cases h'
    rfl
  have curInv : CurInvA σ2 :=
    { tcb := ⟨witTcbRA c0, kh_rt, rfl, rfl⟩
      sc := ⟨_, _, (sck _ _ _).2 (rich_sc_k layA layK lay1)⟩
      active := fun _ y k h => by rw [rsc y k h]; rfl
      notRel := List.not_mem_nil }
  have offOK : OffOKA σ2 := fun h => by
    change (0 : Fl4SpecA64.Word) < 0 at h
    exact absurd h (BitVec.lt_irrefl _)
  have offReady : OffReadyA σ2 := fun y k h => by
    rw [rsc y k h]
    change now.bv.toNat + (0 : Fl4SpecA64.Word).toNat ≤ now.bv.toNat
    simp
  have actIdle : ActIdleA σ2 := by
    refine ⟨fun t h => (by cases h), ?_⟩
    obtain ⟨x, hx, e1, e2, -⟩ := J.actIdle.2
    obtain ⟨y, hy, d⟩ := kh_fwd hx
    refine ⟨y, hy, ?_, ?_, List.not_mem_nil⟩
    · rcases d with rfl | ⟨rfl, rfl⟩ <;> exact e1
    · rcases d with rfl | ⟨rfl, rfl⟩ <;> exact e2
  have curScNotIdle : (σ2).curSc ≠ Fl4SpecA64.idleScPtr → Sched.NotIdleScA M1 (σ2).curSc := fun _ => by
    refine ⟨w1_sc_ne_idleA layA layK lay1, fun c hc e => ?_⟩
    have hc' : c < 1 := lt_of_lt_of_le hc (le_of_eq h1)
    have := congrArg UScalar.val (specPtr_inj (show specPtr (bwv SCb) = specPtr (idleSA IB c) from e))
    rw [vSC, idleSA_val layA hc', ibv] at this
    omega
  have sact : SActA σ2 := ⟨fun u h => (by cases h), witTcbRA c0, kh_rt, Or.inl rfl⟩
  have J3 := wit_stage3A (c0 := c0) (a := a) J
  refine
    { toJStage3EntryA :=
        { toJStage3A := J3
          curInv := curInv
          offOK := offOK
          offReady := offReady
          actIdle := actIdle
          curScNotIdle := curScNotIdle
          validTime := J.validTime
          sact := sact }
      act := rfl
      running := ?_
      curSc := fun _ => ?_
      cur := ?_ }
  · rw [curW2, stA2 rtMem1, rt_stA1]
    exact Or.inl (by simp [sched.TS_RUNNING])
  · rw [curW2, cscW2, scA2 rtMem1, rt_scA1]
  · rw [curW2, inqA2 rtMem1, scA2 rtMem1, rt_scA1]
    have e : bL.mem S1 (inqA (bwv RTb)) = 0#u64 :=
      (rt_word (o := 3592#u64) (k := 3592) (by simp) (by omega)).trans (by simp [rtW])
    rw [e]
    refine ⟨by apply UScalar.eq_of_val_eq; simp, fun h => ?_⟩
    have := congrArg UScalar.val h
    rw [vSC] at this
    simp at this


end rec

/-- **`rich_syscallAG`: `JSyscallA` at the post-`schedule` rich state `richWS c0 …`** (the message `c0` in `x0`–`x6`,
the root TCB running, bound to `vb`, `richWSA` / `richWZA`), at an arbitrary arch state type `A` (`a : A`, `ar : machine.Arch A`),
from the hypotheses of `rich_jStage3EntryA`. -/
theorem rich_syscallAG {A : Type} (c0 : WitMsg) (ar : machine.Arch A) (a : A) (n : U64)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) (hn : n.val = 40) :
    JSyscallA bst (fun _ _ => True) (richWZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1) w1U
      (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val
      ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) 1 (J5A bst)
      (J7A bst (J7R2A bst (w1Ar ar) n)) (richWS c0 1 r now mt sl uw) a (richWSA c0 KB IB 1 now mt sl uw) (richMA IB 1) :=
  wit_syscallA_of (c0 := c0) (a := a)
    (rich_jStage3EntryAG (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) a ar n h1 hsl hr hI hn) h1

/-- `rich_syscallAG` at `A := Unit`. -/
theorem rich_syscallA (c0 : WitMsg) (ar : machine.Arch Unit) (n : U64) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) (hn : n.val = 40) :
    JSyscallA bst (fun _ _ => True) (richWZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1) w1U
      (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val
      ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) 1 (J5A bst)
      (J7A bst (J7R2A bst (w1Ar ar) n)) (richWS c0 1 r now mt sl uw) () (richWSA c0 KB IB 1 now mt sl uw) (richMA IB 1) :=
  rich_syscallAG (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) c0 ar () n h1 hsl hr hI hn

end

end Fl4ProofsA64.P3.Wit.RP
