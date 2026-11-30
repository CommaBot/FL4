-- GENERATED from Fl4Proofs/P2/InvBlkFin.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line stpost, generation 13): `FinOK` after the CNodeDelete-no-PTE decode block

The I/O port's `io_hfin` route (AccessIoEnt) for the frame-cap invocation's Delete arm. The I/O port's
invocation writes only the caller's register / `STATE` words (`KeepA`); the Delete arm also writes capability-slot
words (the target's four words, its `PREV` neighbour's `NEXT` word, its `NEXT` neighbour's `PREV` / `NEXT` words).
Those lie in `region … = .slot q`, disjoint from the node, the TCB fields from offset 224 (AArch64) and the SC words, so every
fact `finish` needs survives them.

* `SlotW K b` (a word of a capability slot), `KeepS K s0 t x` (`KeepA` with slot-word writes too), `SlotOK`
  (the node words and `t`'s TCB fields from offset 224 (AArch64) are no slot words, nor `t`'s SC's `REFILL_MAX`);
* `KeepS.mem`, `KeepS.cur`, `KeepS.sched` (`SchedOK` carried to a `KeepS` state), `KeepS.keepA` (then a `KeepA`
  step), `KeepS.slots` (then slot writes), `KeepS.fin` (`KeepA.fin` with slot writes);
* `SwOK.frameE` (`SwOK.frame` for the prefix writes and slot writes, given the slot words miss the node, the TCB
  fields from offset 3328 and `Ω`), `SwOK.shrink` (`Ω` cut to the SC words of `Scs`);
* the run: `finCap_frame_keep`, `finImm_frame_keep`, `emptySlot_keep`, `del_frame_keep` (deleting a slot holding an
  unmapped (or ASID 0) small RAM frame cap returns `Ok ()` and writes slot words only), `cnDel_keep` (the CNode
  decode at `CNodeDelete` with `length ≥ 2` and the target's facts), `decode_cnode_eq`, `invRep_ok_keep`,
  `decDel_keep` (decode then `invRep`: `KeepS` from the decode state, reply `Ok ()`);
* **`delFin`**: `FinOK` after the decode block at an accepted run's post-prefix state.

No named premise: `delFin` takes the entry facts (`IoPre`, `DelEnt`), the plan's slot a capability slot (`hsl`,
from the plan side's `del_core`), and `hlen : ¬ length < 2`. The latter is a real restriction of the arm: with
`length < 2` the Delete decode returns `TruncatedMessage`, and `invRep` replies through `reply_error`, which (with
`KERNEL_INVOCATION_REPORT_ERROR_IPC = true` and a set IPC buffer) reads and writes a word of the caller's IPC
buffer, a user word outside `IoRS` / `IoWS`. No existing statement changes; no `kernel_entry_reach*` is touched.

AArch64 copy (P2-A64NB): the declarations the NBWait / invocation local paths use; a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.InvDelEnt
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region RegionOK GateField TimerField NullOrFrame TcbSlot
  slotOwner)

/-- A word of a capability slot. -/
def SlotW (K : KLayout) (b : U64) : Prop := ∃ q ∈ K.slots, InW q 32 b

section keep
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {s0 x y : S} {t : U64}

variable (st) in
/-- From `s0`: only `IoTW t` and capability-slot words written, the action `RESUME_CURRENT`, `t` runnable. -/
def KeepS (K : KLayout) (s0 : S) (t : U64) (x : S) : Prop :=
  WritesIn st s0 x (fun b => IoTW t b ∨ SlotW K b) ∧ L.actionW x = sched.ACTION_RESUME_CURRENT ∧
    (L.mem x (stA t) = sched.TS_RESTART ∨ L.mem x (stA t) = sched.TS_RUNNING)

/-- The words `KeepS`'s slot writes must miss, at `s0`. -/
structure SlotOK (K : KLayout) (s0 : S) (t : U64) : Prop where
  nd : ∀ o : U64, o.val < 4288 → ¬ SlotW K (L.nodeAt s0 (L.cpu s0) o)
  tf : ∀ k : U64, 224 ≤ k.val → k.val < 4096 → ¬ SlotW K (core.num.U64.wrapping_add t k)
  mx : ¬ SlotW K (maxA (L.mem s0 (scA t)))

-- a64: not ported KeepS.of_keepA

theorem KeepS.node (h : KeepS st K s0 t x) (o : U64) : L.nodeAt x (L.cpu x) o = L.nodeAt s0 (L.cpu s0) o := by
  rw [h.1.2.1, nodeAt_of_ksb h.1.1]

theorem KeepS.mem (h : KeepS st K s0 t x) {b : U64} (hb : Aligned b) (hn : ¬ IoTW t b) (hs : ¬ SlotW K b) :
    L.mem x b = L.mem s0 b := h.1.2.2 b hb (fun h' => h'.elim hn hs)

theorem KeepS.nd (F : SchedOK (L := L) s0 t) (O : SlotOK (L := L) K s0 t) (h : KeepS st K s0 t x) (o : U64)
    (ho : o.val < 4288) (h8 : o.val % 8 = 0) :
    L.mem x (L.nodeAt x (L.cpu x) o) = L.mem s0 (L.nodeAt s0 (L.cpu s0) o) := by
  rw [h.node]; exact h.mem (F.nd o ho h8).1 (F.nd o ho h8).2 (O.nd o ho)

theorem KeepS.cur (F : SchedOK (L := L) s0 t) (O : SlotOK (L := L) K s0 t) (h : KeepS st K s0 t x) :
    L.curW x = t := by
  unfold LawfulStore.curW
  rw [h.nd F O _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])]; exact F.cur

/-- A TCB field of `t` from offset 3328 on (not `STATE`) is kept by `KeepS`. -/
theorem KeepS.tcbF (F : SchedOK (L := L) s0 t) (O : SlotOK (L := L) K s0 t) (h : KeepS st K s0 t x) {k : U64}
    (h1 : 3328 < k.val) (h2 : k.val < 4096) (h8 : k.val % 8 = 0) :
    L.mem x (core.num.U64.wrapping_add t k) = L.mem s0 (core.num.U64.wrapping_add t k) :=
  h.mem (field_aligned F.tcb h2 h8) (iotw_field F.tcb h2 h1) (O.tf k (by omega) h2)

-- a64: not ported KeepS.sched

-- a64: not ported KeepS.keepA

-- a64: not ported KeepS.slots

/-- **`finish`'s queue reads survive the invocation** (`KeepA.fin` with slot writes): the slot writes miss the
earliest timer's deadline word, the release head's SC word, and that SC's head / refill-time words. -/
theorem KeepS.fin (F : SchedOK (L := L) s0 t) (O : SlotOK (L := L) K s0 t) (Q : QOK (L := L) s0 t)
    (h : KeepS st K s0 t x)
    {R : U64 → Prop} (hnd : NoDue (L := L) s0)
    (htd : L.mem s0 (tmA (L := L) s0) ≠ 0#u64 →
      R (core.num.U64.wrapping_add (L.mem s0 (tmA (L := L) s0)) 3528#u64))
    (hrs : L.mem s0 (rhA (L := L) s0) ≠ 0#u64 → R (scA (L.mem s0 (rhA (L := L) s0))) ∧
      RdHead (L := L) R s0 (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0)))))
    (stm : L.mem s0 (tmA (L := L) s0) ≠ 0#u64 → ¬ SlotW K (tdA (L.mem s0 (tmA (L := L) s0))))
    (srh : L.mem s0 (rhA (L := L) s0) ≠ 0#u64 → ¬ SlotW K (scA (L.mem s0 (rhA (L := L) s0))) ∧
      ¬ SlotW K (headA (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0))))) ∧
      ¬ SlotW K (rtA (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0))))
        (L.rhead s0 (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0))))))) :
    NoDue (L := L) x ∧
    (L.mem x (tmA (L := L) x) ≠ 0#u64 →
      R (core.num.U64.wrapping_add (L.mem x (tmA (L := L) x)) 3528#u64)) ∧
    (L.mem x (rhA (L := L) x) ≠ 0#u64 → R (scA (L.mem x (rhA (L := L) x))) ∧
      RdHead (L := L) R x (L.mem x (scA (L.mem x (rhA (L := L) x))))) := by
  have eT : L.mem x (tmA (L := L) x) = L.mem s0 (tmA (L := L) s0) :=
    h.nd F O _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
  have eR : L.mem x (rhA (L := L) x) = L.mem s0 (rhA (L := L) s0) :=
    h.nd F O _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
  have eC : L.curTime x = L.curTime s0 := by
    unfold LawfulStore.curTime LawfulStore.nodeA
    exact h.nd F O _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
  have eS : ∀ h0 : L.mem s0 (rhA (L := L) s0) ≠ 0#u64,
      L.mem x (scA (L.mem s0 (rhA (L := L) s0))) = L.mem s0 (scA (L.mem s0 (rhA (L := L) s0))) := fun h0 =>
    h.mem (field_aligned (Q.rh h0) (by simp) (by simp)) (iotw_tcb F.tcb (Q.rh h0) (by simp) (by simp))
      (srh h0).1
  have eH : ∀ h0 : L.mem s0 (rhA (L := L) s0) ≠ 0#u64,
      L.rhead x (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0)))) =
        L.rhead s0 (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0)))) := fun h0 => by
    unfold LawfulStore.rhead; exact h.mem (Q.hd h0).1 (Q.hd h0).2.1 (srh h0).2.1
  obtain ⟨n1, n2⟩ := hnd
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show L.mem x (tmA (L := L) x) = 0#u64 ∨ L.mem x (L.nodeAt x (L.cpu x) layout.node.CUR_TIME) <
      L.mem x (tdA (L.mem x (tmA (L := L) x)))
    rw [eT, h.nd F O _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]
    by_cases h0 : L.mem s0 (tmA (L := L) s0) = 0#u64
    · exact Or.inl h0
    right
    have e := h.mem (field_aligned (Q.tm h0) (by simp) (by simp)) (iotw_tcb F.tcb (Q.tm h0) (by simp) (by simp))
      (stm h0)
    unfold tdA at e ⊢
    rw [e]
    exact n1.resolve_left h0
  · show L.mem x (rhA (L := L) x) = 0#u64 ∨ ¬ ((L.refill x (L.mem x (scA (L.mem x (rhA (L := L) x))))
      (L.rhead x (L.mem x (scA (L.mem x (rhA (L := L) x)))))).time ≤ L.curTime x)
    rw [eR, eC]
    by_cases h0 : L.mem s0 (rhA (L := L) s0) = 0#u64
    · exact Or.inl h0
    right
    rw [eS h0, eH h0]
    unfold LawfulStore.refill
    simp only
    rw [h.mem (Q.hd h0).2.2.1 (Q.hd h0).2.2.2 (srh h0).2.2]
    exact n2.resolve_left h0
  · rw [eT]; exact htd
  · rw [eR]; intro h0
    refine ⟨(hrs h0).1, ?_⟩
    rw [eS h0]
    unfold RdHead; rw [eH h0]; exact (hrs h0).2

end keep

/-! ## `SwOK` across slot writes -/

section frame
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} [L : LawfulStore st]
variable {K : KLayout} {T Cs Ω : Set U64} {x y : S} {c : U64} {zc : Nat}

section
variable (F : SwOK st T Cs Ω R W x c zc) (w : WritesIn st x y (fun b => IoPW st x b ∨ SlotW K b))
  (hn : ∀ o : U64, o.val < 4288 → ¬ SlotW K (L.nodeAt x (L.cpu x) o))
  (ht : ∀ t ∈ T, ∀ k : U64, 3328 < k.val → k.val < 4096 → ¬ SlotW K (core.num.U64.wrapping_add t k))
  (ho : ∀ b ∈ Ω, ¬ SlotW K b)
include F w hn

theorem SwOK.nodeE (o : U64) (ho' : o.val < 4288) (h8 : o.val % 8 = 0)
    (hno : ¬ (o.val = 16 ∨ o.val = 40 ∨ o.val = 48)) :
    L.mem y (L.nodeAt y (L.cpu y) o) = L.mem x (L.nodeAt x (L.cpu x) o) := by
  rw [wi_node w]
  refine w.2.2 _ (nodeAt_aligned F.np ho' h8) ?_
  rintro ((⟨o', ho'', e⟩ | ⟨r, hr, e⟩ | e) | hs)
  · by_cases hv : o.val = o'.val
    · omega
    · exact nodeAt_ne F.np ho' (by omega) hv e
  · have hv := congrArg UScalar.val e
    rw [regA_val (F.tp _ F.cT) hr, nodeAt_val F.np ho'] at hv
    have := F.np.disj _ F.cT; omega
  · exact node_ne_field F.np ho' F.cT (F.tp _ F.cT) (by rw [st_val]; omega) e
  · exact hn o ho' hs

omit hn in
include ht in
theorem SwOK.tcbE {t k : U64} (htT : t ∈ T) (hk : k.val < 4096) (h8 : k.val % 8 = 0) (hge : 3328 < k.val) :
    L.mem y (core.num.U64.wrapping_add t k) = L.mem x (core.num.U64.wrapping_add t k) := by
  refine w.2.2 _ (field_aligned (F.tp t htT) hk h8) ?_
  rintro ((⟨o, ho', e⟩ | hi) | hs)
  · exact node_ne_field F.np (by omega) htT (F.tp t htT) hk e.symm
  · exact iotw_tcb (F.tp _ F.cT) (F.tp t htT) hk hge hi
  · exact ht t htT k hge hk hs

omit hn in
include ho in
theorem SwOK.omE {b : U64} (hb : b ∈ Ω) : L.mem y b = L.mem x b := by
  refine w.2.2 _ (F.om b hb).1 ?_
  have htt := F.tp _ F.cT
  have h1 := (F.om b hb).2.1 _ F.cT
  rintro ((⟨o, ho', e⟩ | ⟨r, hr, e⟩ | e) | hs)
  · exact out_ne_node (F.om b hb) F.cpu F.np (by omega) (congrArg UScalar.val e).symm
  · have hv := congrArg UScalar.val e
    rw [regA_val htt hr] at hv; omega
  · have hv := congrArg UScalar.val e
    unfold stA at hv
    rw [tcb_wadd_val htt (by rw [st_val]; omega), st_val] at hv; omega
  · exact ho b hb hs

include ht ho in
/-- **`SwOK` survives the prefix writes and slot writes** missing the node, the TCB fields and `Ω`. -/
theorem SwOK.frameE : SwOK st T Cs Ω R W y c zc := by
  have hcur : L.curW y = L.curW x := F.nodeE w hn _ (by simp [layout.node.CUR_THREAD])
    (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
  have hcsc : L.mem y (L.nodeA y layout.node.CUR_SC) = L.mem x (L.nodeA x layout.node.CUR_SC) :=
    F.nodeE w hn _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  have htm : L.mem y (tmA (L := L) y) = L.mem x (tmA (L := L) x) :=
    F.nodeE w hn _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
      (by simp [layout.node.TIMER_MIN])
  have hrh : L.mem y (rhA (L := L) y) = L.mem x (rhA (L := L) x) :=
    F.nodeE w hn _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by simp [layout.node.RELEASE_HEAD])
  have hcs : ∀ t ∈ T, L.mem y (scA t) = L.mem x (scA t) := fun t htT =>
    F.tcbE w ht htT (k := 3464#u64) (by simp) (by simp) (by simp)
  have hmx : L.rmax y c = L.rmax x c := F.omE w ho (F.q.2.1 _ F.q.2.2.2.2 F.q.2.2.2.1)
  have wfE : RefillsWF st x c zc → RefillsWF st y c zc := fun h =>
    h.agree fun b hb hin => F.omE w ho (F.q.2.1 b hb hin)
  refine ⟨F.tp, ?_, ?_, ?_, ?_, hcsc.trans F.csc, ?_, ⟨?_, F.q.2⟩, ?_, F.acc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w.2.1]; exact F.cpu
  · rw [w.2.1]; exact F.np.ksb w.1
  · exact fun a ha => (F.om a ha).ksb w.1
  · rw [hcur]; exact F.cT
  · rw [hcur, hcs _ F.cT]; exact F.i
  · rw [hmx]; exact fun h => wfE (F.q.1 h)
  · rw [hmx]; exact F.act
  · intro o ho' h8; rw [wi_node w]; exact F.nd o ho' h8
  · rw [hcur]; exact F.sc
  · rw [w.1]; exact F.dt
  · rw [htm]; exact F.td
  · rw [hrh]
    intro h0
    rw [hcs _ (F.rh h0).1]
    refine ⟨(F.rs h0).1, ?_⟩
    rcases (F.rh h0).2 with e | ⟨ho', ho''⟩
    · rw [e]; exact F.acc.head (wfE (F.q.1 F.act))
    · have hb : L.rhead y (L.mem x (scA (L.mem x (rhA (L := L) x)))) =
          L.rhead x (L.mem x (scA (L.mem x (rhA (L := L) x)))) := F.omE w ho ho'
      have := (F.rs h0).2
      unfold RdHead at this ⊢
      rw [hb]; exact this
  · rw [hrh]
    intro h0
    rw [hcs _ (F.rh h0).1]; exact F.rh h0

end

/-- **`Ω` cut to the SC words of `Scs`**: `SwOK` keeps holding (the current SC is in `Scs` with size `Z c`, and the
release head's SC, when there is one, is in `Scs` with its head word inside it). -/
theorem SwOK.shrink {Scs : Set U64} {Z : U64 → Nat} (F : SwOK st T Cs Ω R W x c zc) (hc : c ∈ Scs) (hz : zc = Z c)
    (hrh : L.mem x (rhA (L := L) x) ≠ 0#u64 → L.mem x (scA (L.mem x (rhA (L := L) x))) ∈ Scs ∧
      InSC (L.mem x (scA (L.mem x (rhA (L := L) x)))) (Z (L.mem x (scA (L.mem x (rhA (L := L) x)))))
        (headA (L.mem x (scA (L.mem x (rhA (L := L) x)))))) :
    SwOK st T Cs {b | b ∈ Ω ∧ ∃ c' ∈ Scs, InSC c' (Z c') b} R W x c zc := by
  refine ⟨F.tp, F.cpu, F.np, fun a ha => F.om a ha.1, F.cT, F.csc, F.i,
    ⟨F.q.1, fun b hb hin => ⟨F.q.2.1 b hb hin, c, hc, hz ▸ hin⟩, F.q.2.2⟩, F.act, F.acc, F.nd, F.sc, F.dt, F.td,
    F.rs, fun h0 => ⟨(F.rh h0).1, ?_⟩⟩
  rcases (F.rh h0).2 with e | ⟨ho, hout⟩
  · exact Or.inl e
  · exact Or.inr ⟨⟨ho, _, (hrh h0).1, (hrh h0).2⟩, hout⟩

end frame

/-! ## The run: slot writes -/

section run
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable {K : KLayout}

/-- The capability slots' layout facts (`IoLay.slot8`). -/
abbrev Slot8 (K : KLayout) : Prop := ∀ q ∈ K.slots, q.val % 8 = 0 ∧ q.val + 32 ≤ 2 ^ 64

theorem slotW_of {q o : U64} (hL : Slot8 K) (hq : q ∈ K.slots) (ho : o.val < 32) :
    SlotW K (core.num.U64.wrapping_add q o) := ⟨q, hq, slot_inW (hL q hq).2 ho⟩

theorem slot_al {q o : U64} (hL : Slot8 K) (hq : q ∈ K.slots) (ho : o.val < 32) (h8 : o.val % 8 = 0) :
    Aligned (core.num.U64.wrapping_add q o) := by
  unfold Aligned; rw [slot_word_val (hL q hq).2 ho]; have := (hL q hq).1; omega

-- a64: not ported wr_slotW

-- a64: not ported set_next_keep

-- a64: not ported set_prev_keep

-- a64: not ported set_fb_keep

-- a64: not ported clear_keep

-- a64: not ported emptySlot_keep

-- a64: not ported finCap_frame_keep

-- a64: not ported finImm_frame_keep

-- a64: not ported del_frame_keep

end run

/-! ## The decode block: `KeepS` -/

section dec
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable {K : KLayout}

-- a64: not ported lblD1, lblD2, lblD3, lblD4

-- a64: not ported SlotOK.notT

/-- Two states agreeing on a capability slot's words read its cap alike. -/
theorem cap_agree {x x' : S} {q : U64} (hL : Slot8 K) (hq : q ∈ K.slots)
    (h : ∀ b, SlotW K b → Aligned b → L.mem x' b = L.mem x b) : obj.Slot.cap st q x' = obj.Slot.cap st q x := by
  have e0 : core.num.U64.wrapping_add q 0#u64 = q := by
    apply UScalar.eq_of_val_eq; rw [slot_word_val (hL q hq).2 (by simp)]; simp
  have h0 := h _ (slotW_of hL hq (o := 0#u64) (by simp)) (slot_al hL hq (by simp) (by simp))
  rw [e0] at h0
  unfold obj.Slot.cap
  rw [L.read_pair_eq, L.read_pair_eq, h0, h _ (slotW_of hL hq (by simp)) (slot_al hL hq (by simp) (by simp))]

-- a64: not ported next_agree

-- a64: not ported cnDel_keep

-- a64: not ported decode_cnode_eq

-- a64: not ported invRep_ok_keep

-- a64: not ported decDel_keep

end dec

/-! ## `FinOK` after the decode block -/

section fin
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}

-- a64: not ported IoPre.slotW_region

-- a64: not ported IoPre.node_notSlot

-- a64: not ported IoPre.tcb_notSlot

-- a64: not ported IoPre.sc_notSlot

-- a64: not ported delFin

end fin

end Fl4ProofsA64.P2.PathObl
