/-
# P2 (AArch64): owners of the VM paths' words over `VmLayA` (P2-A64S, for `VmBase`)

The AArch64 base under the generated `P2/AccessVmPre.lean` (x86_64's `VmBase`, the entry facts the VM ReplyRecv
local path shares with the VM-fault one), over AArch64's layout facts `VmLayA` (`P2/VmPre.lean`; x86_64 states
them as `IoLay` / `VmLay`, `P2/AccessIoOwn.lean` / `P2/AccessVmPre.lean`) and the maximal sets `VmRS` / `VmWS`
(x86_64 `IoRS` / `IoWS`, the same definitions):

* `own_node`, `own_tcbw`, `own_tcb_gate`, `fld_state`, `own_tcb_home`, `own_sc`, `own_sc16`, `own_slot_gate`,
  `own_none`: `OwnMap.own` of a node word, a TCB word (gate / home), an SC word, a slot's first two words and a
  word in no region (x86_64 `P2/AccessIoOwn.lean`'s, with `VmLayA` for `IoLay`);
* `st_val`, `bxi_rh` (the release head's thread and SC), `bxi_scin` (an active SC of `Scs` is `SCin`): x86_64
  `P2/AccessIoKeep.lean` / `P2/AccessIoEnt.lean`'s, read off `BXI`;
* `RrDS s`: what a declined VM ReplyRecv run writes, the prefix's `FAULT_IP` and `update_timestamp`'s two node
  words (x86_64 `IoDS`; AArch64's VM-fault path writes no `FAULT_IP`, so its `VmDS` has the node words only).

No premises.
-/
import Fl4ProofsA64.P2.AccessVmTail
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region GateField TimerField GField tcbOwner TcbSlot
  NullOrFrame slotOwner)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S} {K : KLayout} {m : U64 → U64}

theorem own_node (hL : VmLayA K) {c b : U64} (h : InNode K c b) : own K m b = .core c := by
  simp only [own, hL.node c b h]

theorem own_tcbw (hL : VmLayA K) {t off : U64} (ht : K.heap t = some .tcb) (hT : TcbAddr t) (h1 : 224 ≤ off.val)
    (h2 : off.val < 4096) : own K m (fld t off) = tcbOwner m t off.val := by
  have e : (fld t off).val - t.val = off.val := by unfold fld; rw [tcb_wadd_val hT h2]; omega
  simp only [own, hL.tcbw t ht off h1 h2, e]

theorem own_tcb_gate (hL : VmLayA K) {t off : U64} (ht : K.heap t = some .tcb) (hT : TcbAddr t)
    (h1 : 224 ≤ off.val) (h2 : off.val < 4096) (hg : GateField off.val) : own K m (fld t off) = .gate := by
  rw [own_tcbw hL ht hT h1 h2]; simp only [tcbOwner, if_pos hg]

theorem st_val : layout.tcb.STATE.val = 3328 := by simp [layout.tcb.STATE]

theorem fld_state (t : U64) : fld t OwnMap.oSTATE = stA t := by
  have e : OwnMap.oSTATE = layout.tcb.STATE := UScalar.eq_of_val_eq (by rw [st_val, OwnMap.oSTATE_val])
  unfold fld stA; rw [e]

/-- A home word of a `RUNNING` / `RESTART` thread (its queue links included) is its home core's. -/
theorem own_tcb_home (hL : VmLayA K) {t off : U64} (ht : K.heap t = some .tcb) (hT : TcbAddr t)
    (h1 : 224 ≤ off.val) (h2 : off.val < 4096) (hg : ¬ GateField off.val) (htm : ¬ TimerField off.val)
    (hs : m (stA t) = sched.TS_RESTART ∨ m (stA t) = sched.TS_RUNNING) :
    own K m (fld t off) = .core (m (affA t)) := by
  have e1 : fld t OwnMap.oSTATE = stA t := fld_state t
  have e2 : fld t OwnMap.oAFFINITY = affA t := rfl
  rw [own_tcbw hL ht hT h1 h2]
  have q1 : ¬ OwnMap.QueuedState (m (stA t)) := by
    unfold OwnMap.QueuedState
    rcases hs with e | e <;> rw [e] <;> simp [sched.TS_RESTART, sched.TS_RUNNING]
  unfold tcbOwner
  rw [if_neg hg, if_neg htm, e1, e2]
  unfold OwnMap.gOwner
  by_cases hG : GField off.val
  · rw [if_pos hG, if_neg q1]
  · rw [if_neg hG]

theorem own_sc (hL : VmLayA K) {p b : U64} {z : Nat} (hp : K.heap p = some (.sc z)) (hb : InW p (2 ^ z) b)
    (h16 : b.val ≠ p.val + 16) : own K m b = .core (m (scCoreA p)) := by
  have e : fld p 16#u64 = scCoreA p := by unfold fld scCoreA; simp [layout.sc.CORE]
  simp only [own, hL.scw p z hp b hb, if_neg h16, e]

theorem own_sc16 (hL : VmLayA K) {p b : U64} {z : Nat} (hp : K.heap p = some (.sc z)) (hb : InW p (2 ^ z) b)
    (h16 : b.val = p.val + 16) : own K m b = .gate := by
  simp only [own, hL.scw p z hp b hb, if_pos h16]

theorem own_slot_gate (hL : VmLayA K) {p b : U64} (hp : p ∈ K.slots) (hb : InW p 16 b)
    (h : TcbSlot K p ∨ ¬ NullOrFrame (m p)) : own K m b = .gate := by
  have hr := hL.slotw p hp b ⟨hb.1, by have := hb.2; omega⟩
  have h16 : ¬ 16 ≤ b.val - p.val := by have := hb.1; have := hb.2; omega
  simp only [own, hr, slotOwner, if_neg h16]
  by_cases hT : TcbSlot K p
  · rw [if_pos hT]
  · rw [if_neg hT, if_neg (h.resolve_left hT)]

theorem own_none {b : U64} (h : region K b = .none) : own K m b = .gate := by simp only [own, h]

/-- The release head (when there is one) is a thread of `T` whose SC is an active SC of `Scs`. -/
theorem bxi_rh (B : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (h0 : L.mem s (rhA (L := L) s) ≠ 0#u64) :
    L.mem s (rhA (L := L) s) ∈ T ∧ L.mem s (scA (L.mem s (rhA (L := L) s))) ∈ Scs ∧
      L.rmax s (L.mem s (scA (L.mem s (rhA (L := L) s)))) ≠ 0#u64 := by
  obtain ⟨⟨Q, Rq, hq⟩, hb, ⟨hO, -, hX⟩, -, hS⟩ := B
  have hrel := hq.release _ hq.cur
  have hd : L.mem s (rhA (L := L) s) = (Rq (L.cpu s)).headD 0#u64 := hrel.head
  have hm : L.mem s (rhA (L := L) s) ∈ Rq (L.cpu s) := by
    cases hl : Rq (L.cpu s) with
    | nil => rw [hl] at hd; exact absurd hd h0
    | cons r rs => rw [hl] at hd; rw [hd]; simp
  have hT := hrel.mem _ hm
  have ha := hq.inR _ hq.cur _ hm
  have hfl := (hq.released _ hT).2 (by rw [ha]; exact hm)
  have hne := hb.r _ hT hfl
  have hsc := (hX.bound _ hT hne).1
  exact ⟨hT, hsc, (hS.act _ hsc).1 (hb.sact _ hT (Or.inr (Or.inl hfl)) hne)⟩

theorem bxi_scin (B : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) {c : U64} (hc : c ∈ Scs) (ha : L.rmax s c ≠ 0#u64) :
    SCin st s Ω c (Z c) := by
  obtain ⟨-, -, -, -, hS⟩ := B
  exact ⟨(hS.all _ hc).1 ha, fun b hb hi => hS.sub _ ((hS.all _ hc).2.2 b hb hi)⟩

/-- What a declined VM ReplyRecv run writes: the prefix's `FAULT_IP`, then `update_timestamp`'s two node words. -/
def RrDS (s : S) (x : U64) : Prop :=
  x = regA (L.curW s) layout.reg.FAULT_IP ∨ x = L.nodeAt s (L.cpu s) layout.node.CUR_TIME ∨
    x = L.nodeAt s (L.cpu s) layout.node.CONSUMED

end

end Fl4ProofsA64.P2.PathObl
