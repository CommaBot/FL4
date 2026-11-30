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

AArch64 copy (P2-A64I gen 3, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` marks a declaration left out (the chain-state
members); the prefix writes `NEXT_IP - 4`; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.InvBlkFin
import Fl4ProofsA64.P2.AccessIoKeepB
import Fl4ProofsA64.P2.AccessIoB
import Fl4ProofsA64.P2.InvDelEntB  -- a64: x86_64 P2.InvDelEnt
import Fl4ProofsA64.P2.InvP3A  -- a64: x86_64 P3.StPostInvAcc
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region RegionOK GateField TimerField NullOrFrame TcbSlot
  slotOwner)

-- a64: not ported SlotW

section keep
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {s0 x y : S} {t : U64}

-- a64: not ported KeepS

-- a64: not ported SlotOK

theorem KeepS.of_keepA (h : KeepA (L := L) s0 t x) : KeepS st K s0 t x :=
  ⟨h.1.mono fun _ hb => Or.inl hb, h.2⟩

-- a64: not ported KeepS.node

-- a64: not ported KeepS.mem

-- a64: not ported KeepS.nd

-- a64: not ported KeepS.cur

-- a64: not ported KeepS.tcbF

/-- **`SchedOK` carried to a `KeepS` state.** -/
theorem KeepS.sched (F : SchedOK (L := L) s0 t) (O : SlotOK (L := L) K s0 t) (h : KeepS st K s0 t x) :
    SchedOK (L := L) x t := by
  have esc : L.mem x (scA t) = L.mem s0 (scA t) := h.tcbF F O (k := 3464#u64) (by simp) (by simp) (by simp)
  have eiq : L.mem x (inqA t) = L.mem s0 (inqA t) := h.tcbF F O (k := 3592#u64) (by simp) (by simp) (by simp)
  have emx : L.rmax x (L.mem s0 (scA t)) = L.rmax s0 (L.mem s0 (scA t)) := by
    unfold LawfulStore.rmax; exact h.mem F.mx.1 F.mx.2 O.mx
  refine ⟨F.tcb, h.cur F O, ?_, ?_, ?_, ?_, ?_⟩
  · rw [esc]; exact F.sc
  · rw [esc, emx]; exact F.act
  · rw [eiq]; exact F.nr
  · intro o ho h8; rw [h.node]; exact F.nd o ho h8
  · rw [esc]; exact F.mx

/-- `KeepS` then a `KeepA` step. -/
theorem KeepS.keepA (h : KeepS st K s0 t x) (h' : KeepA (L := L) x t y) : KeepS st K s0 t y :=
  ⟨(h.1.trans h'.1).mono fun _ hb => by rcases hb with hb | hb; exact hb; exact Or.inl hb, h'.2⟩

/-- `KeepS` then writes of slot words only. -/
theorem KeepS.slots (F : SchedOK (L := L) s0 t) (O : SlotOK (L := L) K s0 t) (h : KeepS st K s0 t x)
    (w : WritesIn st x y (SlotW K)) : KeepS st K s0 t y := by
  have hn := F.nd layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
  refine ⟨(h.1.trans w).mono fun _ hb => by rcases hb with hb | hb; exact hb; exact Or.inr hb, ?_, ?_⟩
  · unfold LawfulStore.actionW
    rw [wi_node w, h.node, w.2.2 _ hn.1 (O.nd _ (by simp [layout.node.SCHED_ACTION])), ← h.node]
    exact h.2.1
  · have e : L.mem y (stA t) = L.mem x (stA t) :=
      w.2.2 _ (iotw_aligned F.tcb (Or.inr rfl)) (O.tf _ (by rw [st_val]; omega) (by rw [st_val]; omega))
    rw [e]; exact h.2.2

-- a64: not ported KeepS.fin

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

-- a64: not ported SwOK.nodeE

-- a64: not ported SwOK.tcbE

-- a64: not ported SwOK.omE

-- a64: not ported SwOK.frameE

end

-- a64: not ported SwOK.shrink

end frame

/-! ## The run: slot writes -/

section run
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable {K : KLayout}

-- a64: not ported Slot8

-- a64: not ported slotW_of

-- a64: not ported slot_al

theorem wr_slotW {x : S} {q o v : U64} (hL : Slot8 K) (hq : q ∈ K.slots) (ho : o.val < 32) (h8 : o.val % 8 = 0) :
    WritesIn st x (L.wr x (core.num.U64.wrapping_add q o) v) (SlotW K) :=
  (writesIn_wr (slot_al hL hq ho h8)).mono fun _ hb => by subst hb; exact slotW_of hL hq ho

theorem set_next_keep {x x' : S} {q n : U64} (hL : Slot8 K) (hq : q ∈ K.slots)
    (h : obj.Slot.set_next st q x n = ok x') : WritesIn st x x' (SlotW K) := by
  unfold obj.Slot.set_next obj.Slot.next_word at h
  simp only [lift, bind_ok, L.read_eq, L.write_eq] at h
  cases ok_inj_ff h
  exact wr_slotW hL hq (by simp [layout.cte.NEXT]) (by simp [layout.cte.NEXT])

theorem set_prev_keep {x x' : S} {q n : U64} (hL : Slot8 K) (hq : q ∈ K.slots)
    (h : obj.Slot.set_prev st q x n = ok x') : WritesIn st x x' (SlotW K) := by
  unfold obj.Slot.set_prev at h
  simp only [lift, bind_ok, L.write_eq] at h
  cases ok_inj_ff h
  exact wr_slotW hL hq (by simp [layout.cte.PREV]) (by simp [layout.cte.PREV])

theorem set_fb_keep {x x' : S} {q : U64} {v : Bool} (hL : Slot8 K) (hq : q ∈ K.slots)
    (h : obj.Slot.set_first_badged st q x v = ok x') : WritesIn st x x' (SlotW K) := by
  unfold obj.Slot.set_first_badged obj.Slot.next_word at h
  simp only [lift, bind_ok, L.read_eq] at h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  cases v
  · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, L.write_eq] at h
    cases ok_inj_ff h
    exact wr_slotW hL hq (by simp [layout.cte.NEXT]) (by simp [layout.cte.NEXT])
  · simp only [↓reduceIte, lift, bind_ok, L.write_eq] at h
    cases ok_inj_ff h
    exact wr_slotW hL hq (by simp [layout.cte.NEXT]) (by simp [layout.cte.NEXT])

theorem clear_keep {x x' : S} {q : U64} (hL : Slot8 K) (hq : q ∈ K.slots)
    (h : obj.Slot.clear st q x = ok x') : WritesIn st x x' (SlotW K) := by
  unfold obj.Slot.clear at h
  simp only [lift, bind_ok, L.write_eq] at h
  cases ok_inj_ff h
  have w0 : WritesIn st x (L.wr x q 0#u64) (SlotW K) := by
    have e : core.num.U64.wrapping_add q 0#u64 = q := by
      apply UScalar.eq_of_val_eq; rw [slot_word_val (hL q hq).2 (by simp)]; simp
    have := wr_slotW (st := st) (x := x) (v := 0#u64) hL hq (o := 0#u64) (by simp) (by simp)
    rw [e] at this; exact this
  exact ((w0.trans1 (wr_slotW hL hq (by simp) (by simp))).trans1 (wr_slotW hL hq (by simp) (by simp))).trans1
    (wr_slotW hL hq (by simp) (by simp))

/-- **`empty_slot` with a null cleanup writes slot words only**, given the slot and its CDT neighbours (when not
null) are capability slots. -/
theorem emptySlot_keep {x : S} {a : A} {slot : U64} {y : S × A} (hL : Slot8 K) (hd : slot ∈ K.slots)
    (hp : L.mem x (core.num.U64.wrapping_add slot layout.cte.PREV) ≠ 0#u64 →
      L.mem x (core.num.U64.wrapping_add slot layout.cte.PREV) ∈ K.slots)
    (hn : ∀ nx, obj.Slot.next st slot x = ok nx → nx ≠ 0#u64 → nx ∈ K.slots)
    (h : cdt.empty_slot st ar x a slot .Null = ok y) : WritesIn st x y.1 (SlotW K) ∧ y.2 = a := by
  unfold cdt.empty_slot at h
  obtain ⟨c, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  by_cases hb : b = true
  · rw [if_pos hb] at h; cases ok_inj_ff h; exact ⟨WritesIn.refl _ _, rfl⟩
  rw [if_neg hb] at h
  obtain ⟨prev, ep, h⟩ := bind_eq_ok h
  have eprev : prev = L.mem x (core.num.U64.wrapping_add slot layout.cte.PREV) := by
    unfold obj.Slot.prev at ep; simp only [lift, bind_ok, L.read_eq] at ep; exact (ok_inj_ff ep).symm
  obtain ⟨nx, en, h⟩ := bind_eq_ok h
  obtain ⟨fb, -, h⟩ := bind_eq_ok h
  obtain ⟨b1, eb1, h⟩ := bind_eq_ok h
  obtain ⟨s1, es1, h⟩ := bind_eq_ok h
  have w1 : WritesIn st x s1 (SlotW K) := by
    unfold obj.Slot.is_null at eb1
    have e1 := ok_inj_ff eb1
    by_cases hb1 : b1 = true
    · rw [if_pos hb1] at es1; cases ok_inj_ff es1; exact WritesIn.refl _ _
    · rw [if_neg hb1] at es1
      have hne : prev ≠ 0#u64 := fun e0 => hb1 (by rw [← e1]; simp [e0])
      exact set_next_keep hL (eprev ▸ hp (eprev ▸ hne)) es1
  obtain ⟨b2, eb2, h⟩ := bind_eq_ok h
  obtain ⟨s2, es2, h⟩ := bind_eq_ok h
  have w2 : WritesIn st s1 s2 (SlotW K) := by
    unfold obj.Slot.is_null at eb2
    have e2 := ok_inj_ff eb2
    by_cases hb2 : b2 = true
    · rw [if_pos hb2] at es2; cases ok_inj_ff es2; exact WritesIn.refl _ _
    · rw [if_neg hb2] at es2
      have hne : nx ≠ 0#u64 := fun e0 => hb2 (by rw [← e2]; simp [e0])
      have hq := hn nx en hne
      obtain ⟨s3, es3, es2⟩ := bind_eq_ok es2
      obtain ⟨nfb, -, es2⟩ := bind_eq_ok es2
      have w3 := set_prev_keep hL hq es3
      by_cases hf : nfb = true
      · rw [if_pos hf] at es2; exact w3.trans1 (set_fb_keep hL hq es2)
      · rw [if_neg hf] at es2; exact w3.trans1 (set_fb_keep hL hq es2)
  obtain ⟨s3, es3, h⟩ := bind_eq_ok h
  have w3 := clear_keep hL hd es3
  simp only [objects.post_cap_deletion] at h
  cases ok_inj_ff h
  exact ⟨(w1.trans1 w2).trans1 w3, rfl⟩

/-- `finalise_cap` of an unmapped (or ASID 0) non-device non-EPT frame cap: no access, null remainder and
cleanup. -/
theorem finCap_frame_keep {x : S} {a : A} {fp rt asid va : U64} {mp fin : Bool}
    (hm : FrNo st ar x mp asid va fp) {y : (capability.Cap × capability.Cap) × S × A}
    (h : objects.finalise_cap st ar x a (.Frame fp .Small rt false mp false asid va) fin false = ok y) :
    y = ((.Null, .Null), x, a) := by
  unfold objects.finalise_cap objects.finalise_cap_object at h
  simp only [bind_ok] at h
  rcases hm with rfl | rfl | hu
  · cases fin <;> simp at h <;> exact h.symm
  · cases mp <;> cases fin <;> simp at h <;> exact h.symm
  · cases mp <;> by_cases hA : asid = 0#u64 <;> cases fin <;> simp [hA, hu] at h <;> first | exact h.symm | exact h

set_option maxHeartbeats 4000000 in
/-- **`finalise_slot_immediate` on such a frame cap returns at its first round**, the state unchanged, with a null
cleanup. -/
theorem finImm_frame_keep {x : S} {a : A} {slot fp rt asid va : U64} {mp : Bool}
    (hc : obj.Slot.cap st slot x = ok (.Frame fp .Small rt false mp false asid va))
    (hm : FrNo st ar x mp asid va fp) {y : core.result.Result cdt.Finalised error.Exc × S × A}
    (h : cdt.finalise_slot_immediate st ar x a slot = ok y) :
    y = (.Ok { success := true, cleanup := .Null }, x, a) := by
  unfold cdt.finalise_slot_immediate cdt.finalise_slot_immediate_loop at h
  rw [loop] at h
  obtain ⟨cf, hb, h⟩ := bind_eq_ok h
  have hf : layout.WALK_FUEL > 0#u64 := by simp [layout.WALK_FUEL, U64.rMax]
  obtain ⟨v, hv, -⟩ := spec_ex_fd (U64.sub_spec (x := layout.WALK_FUEL) (y := 1#u64)
    (by simp [layout.WALK_FUEL, U64.rMax]))
  unfold cdt.finalise_slot_immediate_loop.body at hb
  simp only [hf, ↓reduceIte, hv, bind_ok, hc, capability.Cap.is_null, Bool.false_eq_true] at hb
  obtain ⟨fin, -, hb⟩ := bind_eq_ok hb
  obtain ⟨⟨⟨rem, cl⟩, s1, a1⟩, hfc, hb⟩ := bind_eq_ok hb
  have e := finCap_frame_keep ar hm hfc
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨hr1, hr2⟩, hs1, ha1⟩ := e
  rw [hr1, hr2, hs1, ha1] at hb
  simp only [cdt.cap_removable, bind_ok, ↓reduceIte, uncurry_apply_pair] at hb
  rw [← ok_inj_ff hb] at h
  try dsimp only at h
  exact (ok_inj_ff h).symm

/-- **Deleting a slot that holds an unmapped (or ASID 0) small RAM frame cap** returns `Ok ()` and writes slot
words only. -/
theorem del_frame_keep {x : S} {a : A} {dest fp rt asid va : U64} {mp : Bool} (hL : Slot8 K) (hd : dest ∈ K.slots)
    (hc : obj.Slot.cap st dest x = ok (.Frame fp .Small rt false mp false asid va))
    (hm : FrNo st ar x mp asid va fp)
    (hp : L.mem x (core.num.U64.wrapping_add dest layout.cte.PREV) ≠ 0#u64 →
      L.mem x (core.num.U64.wrapping_add dest layout.cte.PREV) ∈ K.slots)
    (hn : ∀ nx, obj.Slot.next st dest x = ok nx → nx ≠ 0#u64 → nx ∈ K.slots)
    {y : core.result.Result Unit error.Exc × S × A}
    (h : cdt.delete st ar x a dest true = ok y) : y.1 = .Ok () ∧ WritesIn st x y.2.1 (SlotW K) := by
  unfold cdt.delete at h
  simp only [↓reduceIte] at h
  obtain ⟨⟨r, s1, a1⟩, hf, h⟩ := bind_eq_ok h
  have e := finImm_frame_keep ar hc hm hf
  simp only [Prod.mk.injEq] at e
  obtain ⟨hr, hs1, ha1⟩ := e
  rw [hr, hs1, ha1] at h
  obtain ⟨cf, ecf, h⟩ := bind_eq_ok h
  try simp only [core.result.Result.Insts.CoreOpsTry.branch] at ecf
  rw [← ok_inj_ff ecf] at h
  try dsimp only at h
  obtain ⟨⟨s2, a2⟩, he, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff h]
  exact ⟨rfl, (emptySlot_keep ar hL hd hp hn he).1⟩

end run

/-! ## The decode block: `KeepS` -/

section dec
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable {K : KLayout}

theorem lblD1 : ¬ fl4_abi.label.CNodeDelete < fl4_abi.label.CNodeRevoke := by
  have h1 : fl4_abi.label.CNodeRevoke.val = 21 := by simp [fl4_abi.label.CNodeRevoke]
  have h2 : fl4_abi.label.CNodeDelete.val = 22 := by simp [fl4_abi.label.CNodeDelete]
  scalar_tac
theorem lblD2 : ¬ fl4_abi.label.CNodeDelete > fl4_abi.label.CNodeRotate := by
  have h1 : fl4_abi.label.CNodeRotate.val = 28 := by simp [fl4_abi.label.CNodeRotate]
  have h2 : fl4_abi.label.CNodeDelete.val = 22 := by simp [fl4_abi.label.CNodeDelete]
  scalar_tac
theorem lblD3 : ¬ fl4_abi.label.CNodeDelete ≥ fl4_abi.label.CNodeCopy := by
  have h1 : fl4_abi.label.CNodeCopy.val = 24 := by simp [fl4_abi.label.CNodeCopy]
  have h2 : fl4_abi.label.CNodeDelete.val = 22 := by simp [fl4_abi.label.CNodeDelete]
  scalar_tac
theorem lblD4 : ¬ fl4_abi.label.CNodeDelete = fl4_abi.label.CNodeRevoke := by
  intro e
  have h1 : fl4_abi.label.CNodeRevoke.val = 21 := by simp [fl4_abi.label.CNodeRevoke]
  have h2 : fl4_abi.label.CNodeDelete.val = 22 := by simp [fl4_abi.label.CNodeDelete]
  have := congrArg UScalar.val e; omega

/-- A slot word is no `IoTW t` word (`SlotOK.tf`). -/
theorem SlotOK.notT {s0 : S} {t b : U64} (F : SchedOK (L := L) s0 t) (O : SlotOK (L := L) K s0 t) (hs : SlotW K b) :
    ¬ IoTW t b := by
  rintro (⟨r, hr, e⟩ | e)
  · obtain ⟨k, hk, ek⟩ := regA_eq F.tcb hr
    rw [ek] at e; subst e
    exact O.tf k (by omega) (by omega) hs
  · subst e
    exact O.tf _ (by rw [st_val]; omega) (by rw [st_val]; omega) hs

-- a64: not ported cap_agree

theorem next_agree {x x' : S} {q : U64} (hL : Slot8 K) (hq : q ∈ K.slots)
    (h : ∀ b, SlotW K b → Aligned b → L.mem x' b = L.mem x b) : obj.Slot.next st q x' = obj.Slot.next st q x := by
  unfold obj.Slot.next obj.Slot.next_word
  simp only [lift, bind_ok, L.read_eq]
  rw [h _ (slotW_of hL hq (by simp [layout.cte.NEXT])) (slot_al hL hq (by simp [layout.cte.NEXT])
    (by simp [layout.cte.NEXT]))]

/-- **The Delete decode writes `IoTW t` and slot words only** (from the decode state `x`, where `t` is current,
schedulable, the action `RESUME_CURRENT`), returning `Ok ()`: `set_thread_state RESTART`, then the frame's
deletion. -/
theorem cnDel_keep {x : S} {a : A} {t length buf cp cr cg cgb dest fp rt asid va : U64} {mp : Bool}
    {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (F : SchedOK (L := L) x t) (O : SlotOK (L := L) K x t) (ha : L.actionW x = sched.ACTION_RESUME_CURRENT)
    (hr : L.mem x (stA t) = sched.TS_RESTART ∨ L.mem x (stA t) = sched.TS_RUNNING)
    (hL : Slot8 K) (hlen : ¬ length < 2#u64)
    (hlk : cspace.lookup_target_slot st x (.CNode cp cr cg cgb) (L.mem x (regA t layout.reg.X2))
      (L.mem x (regA t layout.reg.X3)) = ok (.Ok dest))
    (hd : dest ∈ K.slots) (hc : obj.Slot.cap st dest x = ok (.Frame fp .Small rt false mp false asid va))
    (hm : ∀ x3, sched.set_thread_state st x t sched.TS_RESTART = ok x3 → FrNo st ar x3 mp asid va fp)
    (hp : L.mem x (core.num.U64.wrapping_add dest layout.cte.PREV) ≠ 0#u64 →
      L.mem x (core.num.U64.wrapping_add dest layout.cte.PREV) ∈ K.slots)
    (hn : ∀ nx, obj.Slot.next st dest x = ok nx → nx ≠ 0#u64 → nx ∈ K.slots)
    {y : core.result.Result Unit error.Exc × S × A}
    (h : cnode.decode st ar x a fl4_abi.label.CNodeDelete length (.CNode cp cr cg cgb) buf ex = ok y) :
    y.1 = .Ok () ∧ KeepS st K x t y.2.1 := by
  unfold cnode.decode at h
  rw [if_neg lblD1, if_neg lblD2, if_neg hlen, cur_thread_ok, F.cur] at h
  simp only [bind_ok] at h
  rw [sarg0_reg, sarg1_reg, reg_ok, reg_ok] at h
  simp only [bind_ok] at h
  rw [hlk] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lblD3, lblD4, ↓reduceIte] at h
  obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
  have K3 : KeepA (L := L) x t s3 := (KeepA.refl ha hr).sts F (Or.inl rfl) hs3
  have ag : ∀ b, SlotW K b → Aligned b → L.mem s3 b = L.mem x b := fun b hs hb =>
    K3.mem hb (O.notT F hs)
  have hc3 : obj.Slot.cap st dest s3 = ok (.Frame fp .Small rt false mp false asid va) := by
    rw [cap_agree hL hd ag]; exact hc
  have ep : L.mem s3 (core.num.U64.wrapping_add dest layout.cte.PREV) =
      L.mem x (core.num.U64.wrapping_add dest layout.cte.PREV) :=
    ag _ (slotW_of hL hd (by simp [layout.cte.PREV])) (slot_al hL hd (by simp [layout.cte.PREV])
      (by simp [layout.cte.PREV]))
  obtain ⟨hy1, wd⟩ := del_frame_keep ar hL hd hc3 (hm s3 hs3) (by rw [ep]; exact hp)
    (fun nx e => hn nx (by rw [← next_agree hL hd ag]; exact e)) h
  exact ⟨hy1, (KeepS.of_keepA K3).slots F O wd⟩

/-- `decode_invocation` on a CNode cap (second phase) is the CNode decode. -/
theorem decode_cnode_eq {x : S} {a : A} {lbl length slot buf cp cr cg cgb : U64} {b1 b2 b3 : Bool}
    {ex : Aeneas.Std.Array obj.Slot 3#usize} :
    syscall.decode_invocation st ar x a lbl length slot (.CNode cp cr cg cgb) b1 b2 b3 false buf ex =
      cnode.decode st ar x a lbl length (.CNode cp cr cg cgb) buf ex := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- **`invRep` of `Ok`** from a `KeepS` state where `t` is current: `reply_success_empty` and `set_thread_state
RUNNING` when `t` is `RESTART`; result `Ok ()`. -/
theorem invRep_ok_keep {s0 x : S} {t : U64} {a : A} {z : S × A × core.result.Result Unit error.Exc}
    (F : SchedOK (L := L) s0 t) (O : SlotOK (L := L) K s0 t) (hk : KeepS st K s0 t x)
    (h : invRep st t x a (.Ok ()) = ok z) : z.2.2 = .Ok () ∧ KeepS st K s0 t z.1 := by
  have Fx := hk.sched F O
  unfold invRep at h
  obtain ⟨i6, -, h⟩ := bind_eq_ok h
  obtain ⟨t1, et1, h⟩ := bind_eq_ok h
  cases ok_inj_ff h
  refine ⟨rfl, ?_⟩
  by_cases hi : i6 = sched.TS_RESTART
  · rw [if_pos hi] at et1
    obtain ⟨s5, es5, et1⟩ := bind_eq_ok et1
    have k5 : KeepA (L := L) x t s5 := by
      unfold msg.reply_success_empty at es5
      rw [set_reg_ok'] at es5; simp only [bind_ok] at es5
      obtain ⟨mi, -, es5⟩ := bind_eq_ok es5
      unfold msg.set_msg_info at es5
      obtain ⟨w, -, es5⟩ := bind_eq_ok es5
      rw [set_reg_ok'] at es5
      cases ok_inj_ff es5
      exact ((KeepA.refl hk.2.1 hk.2.2).wr_reg Fx rB384).wr_reg Fx rM384
    exact hk.keepA (k5.sts Fx (Or.inr rfl) et1)
  · rw [if_neg hi] at et1
    cases ok_inj_ff et1
    exact hk

/-- **The decode block's footprint**: from the decode state `x`, the Delete decode then `invRep` write `IoTW t`
and slot words only, and the reply is `Ok ()`. -/
theorem decDel_keep {x : S} {a : A} {t length buf cp cr cg cgb dest fp rt asid va slot : U64} {mp : Bool}
    {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (F : SchedOK (L := L) x t) (O : SlotOK (L := L) K x t) (ha : L.actionW x = sched.ACTION_RESUME_CURRENT)
    (hr : L.mem x (stA t) = sched.TS_RESTART ∨ L.mem x (stA t) = sched.TS_RUNNING)
    (hL : Slot8 K) (hlen : ¬ length < 2#u64)
    (hlk : cspace.lookup_target_slot st x (.CNode cp cr cg cgb) (L.mem x (regA t layout.reg.X2))
      (L.mem x (regA t layout.reg.X3)) = ok (.Ok dest))
    (hd : dest ∈ K.slots) (hc : obj.Slot.cap st dest x = ok (.Frame fp .Small rt false mp false asid va))
    (hm : ∀ x3, sched.set_thread_state st x t sched.TS_RESTART = ok x3 → FrNo st ar x3 mp asid va fp)
    (hp : L.mem x (core.num.U64.wrapping_add dest layout.cte.PREV) ≠ 0#u64 →
      L.mem x (core.num.U64.wrapping_add dest layout.cte.PREV) ∈ K.slots)
    (hn : ∀ nx, obj.Slot.next st dest x = ok nx → nx ≠ 0#u64 → nx ∈ K.slots)
    {y : core.result.Result Unit error.Exc × S × A} {z : S × A × core.result.Result Unit error.Exc}
    (hy : syscall.decode_invocation st ar x a fl4_abi.label.CNodeDelete length slot (.CNode cp cr cg cgb)
      true true true false buf ex = ok y)
    (hz : invRep st t y.2.1 y.2.2 y.1 = ok z) : z.2.2 = .Ok () ∧ KeepS st K x t z.1 := by
  rw [decode_cnode_eq] at hy
  obtain ⟨hy1, k1⟩ := cnDel_keep ar F O ha hr hL hlen hlk hd hc hm hp hn hy
  rw [hy1] at hz
  exact invRep_ok_keep F O k1 hz

end dec

/-! ## `FinOK` after the decode block -/

section fin
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}

/-- A slot word's region is a slot. -/
theorem IoPre.slotW_region (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {b : U64} (h : SlotW K b) :
    ∃ q, region K b = .slot q := by
  obtain ⟨q, hq, hb⟩ := h; exact ⟨q, P.lay.slotw q hq b hb⟩

theorem IoPre.node_notSlot (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {o : U64} (ho : o.val < 4288) :
    ¬ SlotW K (L.nodeAt s (L.cpu s) o) := fun hs => by
  obtain ⟨q, hq⟩ := P.slotW_region hs
  rw [P.lay.node _ _ (P.inNode o ho)] at hq; cases hq

theorem IoPre.tcb_notSlot (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {t k : U64} (ht : K.heap t = some .tcb)
    (h1 : 224 ≤ k.val) (h2 : k.val < 4096) : ¬ SlotW K (core.num.U64.wrapping_add t k) := fun hs => by
  obtain ⟨q, hq⟩ := P.slotW_region hs
  have := P.lay.tcbw t ht k h1 h2
  unfold fld at this
  rw [this] at hq; cases hq

theorem IoPre.sc_notSlot (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {c : U64} {zb : Nat}
    (hc : K.heap c = some (.sc zb)) {b : U64} (hin : InSC c zb b) : ¬ SlotW K b := fun hs => by
  obtain ⟨q, hq⟩ := P.slotW_region hs
  rw [P.lay.scw c zb hc b ⟨hin.1, hin.2⟩] at hq; cases hq

set_option maxHeartbeats 4000000 in
/-- (stpost gen 13) **`FinOK` after the CNodeDelete-no-PTE decode block** (the I/O port's `io_hfin` route with the
Delete arm's slot writes): at an accepted run's post-prefix state `s2` (`InvChk`), a decode of the CNode cap at the
plan's slot at `CNodeDelete` with `length ≥ 2`, then `invRep`, reply `Ok ()` and leave `FinOK`. Inputs: `IoPre` and
`DelEnt` at the entry, the plan's slot a capability slot, the write set `W` covering the prefix words (`IoWr`) and
the caller's `STATE`. -/
theorem delFin {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {a : A}
    {nx : U64} {s1 s2 : S} {a1 : A} {length buf : U64} {cap : capability.Cap}
    {y : (core.result.Result Unit error.Exc) × S × A} {z : S × A × core.result.Result Unit error.Exc}
    {W : U64 → Prop} {gS : machine.Store S} [GRd gS st (IoRS (st := st) K Locks s)] [GWr gS st W]
    (P : IoPre st K K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s)
    (hW : IoWr st W K.heap.scBits s) (hsw : W (stA (L.curW s)))
    (E : DelEnt st K Cs Locks p s) (hsl : p.slot ∈ K.slots) (hlen : ¬ length < 2#u64)
    (hvs : ∀ sl fp rt asid va, sl ∈ K.slots →
      obj.Slot.cap st sl s = ok (.Frame fp .Small rt false true false asid va) → asid ≠ 0#u64 →
      localinv.small_page_entry st s asid va ≠ ok (some 0#u64) ∧
        VsRd st K s asid va)
    (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hcap : obj.Slot.cap st p.slot s2 = ok cap)
    (hy : syscall.decode_invocation st ar s2 a1 fl4_abi.label.CNodeDelete length p.slot cap true true true false
      buf p.extra = ok y)
    (hz : invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z) :
    z.2.2 = .Ok () ∧ FinOK (L := L) gS (IoRS (st := st) K Locks s) W ar s z.1 z.2.1 := by
  obtain ⟨cp, cr, cg, cgb, dest, fp, rt, asid, va, mp, Cw, hcs, hlk, hdc, hm, hC, hcl, hWk, hd, -, -, hpv, hnx⟩ := E
  obtain ⟨-, es1, eu, eac, ey, ehere, -⟩ := C
  have Ent := P.ent (Locks := Locks) hW
  have Hf := here_facts ehere
  have I := IoS2.of_ent hA Ent es1 eu Hf.sc
  have hct : L.curW s2 = L.curW s := I.cur
  have hL : Slot8 K := fun q hq => ⟨P.lay.slot8 q hq, P.lay.slotf q hq⟩
  have w0 := prefix_writes ar hA P.tp P.np P.cT es1 eu
  have ag : ∀ b, SlotW K b → Aligned b → L.mem s2 b = L.mem s b := fun b hs hb => by
    obtain ⟨q, hq, hbq⟩ := hs
    exact P.slot_keep w0 hq hbq hb
  -- the invoked cap is the CNode cap
  have hcap' : cap = .CNode cp cr cg cgb := by
    rw [cap_agree hL hsl ag, hcs] at hcap; exact (ok_inj_ff hcap).symm
  subst hcap'
  -- the registers `R10`, `R8`
  have tk : ∀ k : U64, k.val < 4096 → k.val % 8 = 0 → k.val ≠ 528 →  -- a64: 392->528
      L.mem s2 (core.num.U64.wrapping_add (L.curW s) k) = L.mem s (core.num.U64.wrapping_add (L.curW s) k) :=
    fun k h1 h2 h3 => w0.2.2 _ (field_aligned P.tA h1 h2) (preW_tcb P.tA P.np P.cT h1 h3)
  have r10 : L.mem s2 (regA (L.curW s) layout.reg.X2) = L.mem s (regA (L.curW s) layout.reg.X2) := by
    have e := reg_keepK (st := st) P.tA (r := layout.reg.X2) (by simp [layout.reg.X2])
      (by simp [layout.reg.X2]) tk
    rw [reg_ok, reg_ok] at e; exact ok_inj_ff e
  have r8 : L.mem s2 (regA (L.curW s) layout.reg.X3) = L.mem s (regA (L.curW s) layout.reg.X3) := by
    have e := reg_keepK (st := st) P.tA (r := layout.reg.X3) (by simp [layout.reg.X3])
      (by simp [layout.reg.X3]) tk
    rw [reg_ok, reg_ok] at e; exact ok_inj_ff e
  -- the target lookup at `s2`
  have slotK : ∀ p r, Cw p r → ∀ m, cspace.mask r = ok m → ∀ x : U64,
      obj.Slot.cap st (cnSlot p (x &&& m)) s2 = obj.Slot.cap st (cnSlot p (x &&& m)) s :=
    fun p r hp m hm x => cap_agree hL (hWk p r m x hp hm).1 ag
  have hCn' : ∀ p1 r1 gs1 g1, capability.Cap.CNode cp cr cg cgb = .CNode p1 r1 gs1 g1 → Cw p1 r1 := by
    intro p1 r1 gs1 g1 e; cases e; exact hC
  have hlk2 : cspace.lookup_target_slot st s2 (.CNode cp cr cg cgb) (L.mem s2 (regA (L.curW s) layout.reg.X2))
      (L.mem s2 (regA (L.curW s) layout.reg.X3)) = ok (.Ok dest) := by
    rw [r10, r8]
    unfold cspace.lookup_target_slot cspace.lookup_slot_for_cnode_op at hlk ⊢
    simp only [bind_ok, ↓reduceIte] at hlk ⊢
    by_cases d1 : L.mem s (regA (L.curW s) layout.reg.X3) < 1#u64
    · rw [if_pos d1] at hlk; simp at hlk
    rw [if_neg d1] at hlk ⊢
    by_cases d2 : L.mem s (regA (L.curW s) layout.reg.X3) > cspace.WORD_BITS
    · rw [if_pos d2] at hlk; simp at hlk
    rw [if_neg d2] at hlk ⊢
    unfold cspace.resolve_address_bits at hlk ⊢
    obtain ⟨res, eres, hl⟩ := bind_eq_ok hlk
    have eres' := rab_loop_congr2 st Cw slotK hcl 66 _ _ 65#u64 res (by simp) hCn' eres
    rw [eres']; simp only [bind_ok]; exact hl
  -- the target's facts at `s2`
  have hdc2 : obj.Slot.cap st dest s2 = ok (.Frame fp .Small rt false mp false asid va) := by
    rw [cap_agree hL hd ag]; exact hdc
  have hpv2 : L.mem s2 (core.num.U64.wrapping_add dest layout.cte.PREV) ≠ 0#u64 →
      L.mem s2 (core.num.U64.wrapping_add dest layout.cte.PREV) ∈ K.slots := by
    rw [ag _ (slotW_of hL hd (by simp [layout.cte.PREV])) (slot_al hL hd (by simp [layout.cte.PREV])
      (by simp [layout.cte.PREV]))]
    exact fun h0 => (hpv h0).1
  have hnx2 : ∀ nx, obj.Slot.next st dest s2 = ok nx → nx ≠ 0#u64 → nx ∈ K.slots := fun nx e h0 =>
    (hnx nx (by rw [← next_agree hL hd ag]; exact e) h0).1
  -- the scheduler facts at `s2` (io_hfin)
  have ha2 : L.actionW s2 = sched.ACTION_RESUME_CURRENT := by
    rw [eq_of_spec_fd (sched.action.spec (L := L) s2)] at eac; exact ok_inj_ff eac
  have hy2 : L.mem s2 (yieldA (L.curW s)) = 0#u64 := by
    rw [eq_ok_of_spec (obj.Tcb.yield_to.spec (L := L) s2 (L.curW s))] at ey; exact ok_inj_ff ey
  have hrun : L.mem s2 (stA (L.curW s)) = sched.TS_RESTART ∨ L.mem s2 (stA (L.curW s)) = sched.TS_RUNNING := by
    rw [I.st]; exact Ent.run
  have A0 := Ent.acc
  have hK0 := SchedOK.of_sw I.F (by rw [hct]; exact Hf.sc) (by rw [hct]; exact Hf.nr)
  rw [hct] at hK0
  have hK : SchedOK (L := L) s2 (L.curW s) := hK0
  -- the slot words miss the node, the TCB fields and the SC words
  have hn2 : ∀ o : U64, o.val < 4288 → ¬ SlotW K (L.nodeAt s2 (L.cpu s2) o) := fun o ho => by
    rw [I.cp, nodeAt_of_ksb I.k]; exact P.node_notSlot ho
  have hmx : ¬ SlotW K (maxA (L.mem s2 (scA (L.curW s)))) := by
    rw [← hct, I.F.i]
    exact P.sc_notSlot (P.hSc _ P.cscS) I.F.q.2.2.2.1
  have O : SlotOK (L := L) K s2 (L.curW s) :=
    ⟨hn2, fun k h1 h2 => P.tcb_notSlot (P.hT _ P.cT) h1 h2, hmx⟩
  -- the run
  have hm3 : ∀ x3, sched.set_thread_state st s2 (L.curW s) sched.TS_RESTART = ok x3 →
      FrNo st ar x3 mp asid va fp := by
    intro x3 hs3
    have K3 : KeepA (L := L) s2 (L.curW s) x3 := (KeepA.refl ha2 hrun).sts hK (Or.inl rfl) hs3
    rcases hm with h0 | h0 | hn
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · cases mp with
      | false => exact Or.inl rfl
      | true =>
        by_cases hA : asid = 0#u64
        · exact Or.inr (Or.inl hA)
        · obtain ⟨-, hV⟩ := hvs dest fp rt asid va hd hdc hA
          refine Or.inr (Or.inr (fun a' => unmap_nop ar (fun b hb => ?_) ?_ hV hn a'))
          · rw [L.read_eq, L.read_eq, K3.mem hb.1 (P.vs_notIoTW hb), w0.2.2 b hb.1 (P.vs_notPreW hb)]
          · rw [L.ks_base_eq, L.ks_base_eq, K3.1.1, w0.1]
  obtain ⟨hz2, kz⟩ := decDel_keep ar hK O ha2 hrun hL hlen hlk2 hd hdc2 hm3 hpv2 hnx2 hy hz
  refine ⟨hz2, ?_⟩
  -- `Ω` cut to the SC words
  have hrh0 : L.mem s (rhA (L := L) s) ≠ 0#u64 → L.mem s (scA (L.mem s (rhA (L := L) s))) ∈ K.heap.scs ∧
      InSC (L.mem s (scA (L.mem s (rhA (L := L) s)))) (K.heap.scBits (L.mem s (scA (L.mem s (rhA (L := L) s)))))
        (headA (L.mem s (scA (L.mem s (rhA (L := L) s))))) := fun h0 => by
    obtain ⟨-, hc, -⟩ := bxi_rh P.bxi h0
    obtain ⟨⟨Q, Rq, hq⟩, hbd, ⟨hO, -, hX⟩, -, hS⟩ := P.bxi
    obtain ⟨hP, hz⟩ := hO.sc _ hc
    obtain ⟨h8, h128, -⟩ := sc_lo hP hz
    have hh := headA_val' hP hz
    exact ⟨hc, by omega, by omega⟩
  have F0' := I.F0.shrink P.cscS rfl hrh0
  have F2' := F0'.frame I.w
  have rh0' : RhSc st {b | b ∈ Ω ∧ ∃ c' ∈ K.heap.scs, InSC c' (K.heap.scBits c') b} s := fun h0 => by
    obtain ⟨-, hc, ha⟩ := bxi_rh P.bxi h0
    obtain ⟨hW', hΩ⟩ := bxi_scin P.bxi hc ha
    exact ⟨_, hW', fun b hb hin => ⟨hΩ b hb hin, _, hc, hin⟩⟩
  have rh2' := rh0'.frame F0' I.w
  have Q0 := QOK.of_sw F2' rh2' I.tm
  rw [hct] at Q0
  have ho' : ∀ b ∈ {b | b ∈ Ω ∧ ∃ c' ∈ K.heap.scs, InSC c' (K.heap.scBits c') b}, ¬ SlotW K b := by
    rintro b ⟨-, c', hc', hin⟩
    exact P.sc_notSlot (P.hSc _ hc') hin
  have stm : L.mem s2 (tmA (L := L) s2) ≠ 0#u64 → ¬ SlotW K (tdA (L.mem s2 (tmA (L := L) s2))) := fun h0 => by
    unfold tdA
    exact P.tcb_notSlot (I.tm h0) (by simp) (by simp)
  have srh : L.mem s2 (rhA (L := L) s2) ≠ 0#u64 → ¬ SlotW K (scA (L.mem s2 (rhA (L := L) s2))) ∧
      ¬ SlotW K (headA (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2))))) ∧
      ¬ SlotW K (rtA (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2))))
        (L.rhead s2 (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2)))))) := fun h0 => by
    refine ⟨?_, ?_⟩
    · unfold scA; exact P.tcb_notSlot (F2'.rh h0).1 (by simp) (by simp)
    obtain ⟨zr, hW', hΩ⟩ := rh2' h0
    obtain ⟨h8, hmm, hfit⟩ := hW'.bounds
    obtain ⟨h96, -, -, hhd, -, hrt⟩ := hW'.inside
    obtain ⟨e1, e2, e3⟩ := hrt _ hW'.head_lt
    exact ⟨ho' _ (hΩ _ (by unfold Aligned; omega) ⟨by omega, by omega⟩),
      ho' _ (hΩ _ (by unfold Aligned; omega) ⟨by omega, by omega⟩)⟩
  have FIN := kz.fin hK O Q0 Hf.nd I.F.td I.F.rs stm srh
  have hcur3 : L.curW z.1 = L.curW s := kz.cur hK O
  have w3 : WritesIn st s2 z.1 (fun b => IoPW st s2 b ∨ SlotW K b) :=
    kz.1.mono fun b hb => hb.imp_left fun h => Or.inr (by rw [hct]; exact h)
  have Fz := F2'.frameE w3 hn2 (fun t ht k h1 h2 => P.tcb_notSlot ht (by omega) h2) ho'
  refine FinOK.of_sw hA (kz.1.1.trans I.k) (kz.1.2.1.trans I.cp) FIN.1 kz.2.1 Fz ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    (by rw [hcur3]; exact SWr.of_W hsw)
  · rw [hcur3]
    exact (kz.tcbF hK O (k := 3472#u64) (by simp) (by simp) (by simp)).trans hy2
  · rw [hcur3]; exact kz.2.2
  · rw [hcur3]; exact A0.ryl
  · rw [hcur3]; exact A0.rst
  · rw [hcur3]; exact A0.rfi
  · rw [hcur3]; exact A0.wnx
  · rw [hcur3]; exact A0.rin

end fin

end Fl4ProofsA64.P2.PathObl
