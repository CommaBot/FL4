-- GENERATED from Fl4Proofs/P2/InvTrunc.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line stpost, generation 14): the truncated CNodeDelete (`length < 2`) decode block

A Delete with fewer than two message words is accepted by `localinv.plan`; its decode returns `TruncatedMessage`
without touching the store, and `invRep` replies through `syscall.reply_error`, which (with
`KERNEL_INVOCATION_REPORT_ERROR_IPC = true` and the IPC buffer set) reads and writes the caller's buffer word
`DEBUG_MESSAGE_START + 1`, a **user word**. This module proves the block on any store reading `IoRS s` and the
aligned user words as `st` (`truncAcc`), and `FinOK` after it (`truncFin`), for writes `IoTW t ∪ {aligned user
words}`:

* `UserW K b` (an aligned user word), `KeepU` / `UsrOK` / `KeepU.fin` / `SwOK.frameU` (InvBlkFin's `KeepS` /
  `SlotOK` / `KeepS.fin` / `SwOK.frameE` with user words for slot words), `IoPre.node_notUser`,
  `IoPre.tcb_notUser`, `IoPre.sc_notUser` (user words have region `.none`);
* `cnode_decode_trunc` (no store access), `error_mrs_trunc`, `syscall.reply_error.guard_trunc`, `truncRun` (the st
  run: reply `Ok ()`, `KeepU` from the decode state);
* **`truncAcc`**, **`truncFin`**.

Named premise: [J] `InvBufJ` (the caller's IPC buffer words, when the buffer is set, are aligned user words).
No existing statement changes; no `kernel_entry_reach*` is touched.

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.InvBlkFin
import Fl4ProofsA64.P2.AccessIoKeepB  -- a64: `KeepA` (x86_64 via InvBlkFin)
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region RegionOK GateField TimerField NullOrFrame TcbSlot
  slotOwner)

/-- An aligned user word. -/
def UserW (K : KLayout) (b : U64) : Prop := Aligned b ∧ b ∈ K.user

/-- [J] **The caller's IPC buffer words are aligned user words**: at `s`, when the current thread's receive-side
buffer lookup gives a non-zero `b`, each word `b + 8 i` (`i < 512`) is aligned and a user word. -/
def InvBufJ {S : Type} (st : machine.Store S) [L : LawfulStore st] (K : KLayout) (s : S) : Prop :=
  ∀ b, msg.lookup_ipc_buffer st s true (L.curW s) = ok b → b ≠ 0#u64 → ∀ i : U64, i.val < 512 →
    UserW K (core.num.U64.wrapping_add b (core.num.U64.wrapping_mul i 8#u64))

section keepU
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {s0 x y : S} {t : U64}

variable (st) in
/-- From `s0`: only `IoTW t` and capability-slot words written, the action `RESUME_CURRENT`, `t` runnable. -/
def KeepU (K : KLayout) (s0 : S) (t : U64) (x : S) : Prop :=
  WritesIn st s0 x (fun b => IoTW t b ∨ UserW K b) ∧ L.actionW x = sched.ACTION_RESUME_CURRENT ∧
    (L.mem x (stA t) = sched.TS_RESTART ∨ L.mem x (stA t) = sched.TS_RUNNING)

/-- The words `KeepU`'s slot writes must miss, at `s0`. -/
structure UsrOK (K : KLayout) (s0 : S) (t : U64) : Prop where
  nd : ∀ o : U64, o.val < 4288 → ¬ UserW K (L.nodeAt s0 (L.cpu s0) o)
  tf : ∀ k : U64, 224 ≤ k.val → k.val < 4096 → ¬ UserW K (core.num.U64.wrapping_add t k)
  mx : ¬ UserW K (maxA (L.mem s0 (scA t)))

theorem KeepU.of_keepA (h : KeepA (L := L) s0 t x) : KeepU st K s0 t x :=
  ⟨h.1.mono fun _ hb => Or.inl hb, h.2⟩

theorem KeepU.node (h : KeepU st K s0 t x) (o : U64) : L.nodeAt x (L.cpu x) o = L.nodeAt s0 (L.cpu s0) o := by
  rw [h.1.2.1, nodeAt_of_ksb h.1.1]

theorem KeepU.mem (h : KeepU st K s0 t x) {b : U64} (hb : Aligned b) (hn : ¬ IoTW t b) (hs : ¬ UserW K b) :
    L.mem x b = L.mem s0 b := h.1.2.2 b hb (fun h' => h'.elim hn hs)

theorem KeepU.nd (F : SchedOK (L := L) s0 t) (O : UsrOK (L := L) K s0 t) (h : KeepU st K s0 t x) (o : U64)
    (ho : o.val < 4288) (h8 : o.val % 8 = 0) :
    L.mem x (L.nodeAt x (L.cpu x) o) = L.mem s0 (L.nodeAt s0 (L.cpu s0) o) := by
  rw [h.node]; exact h.mem (F.nd o ho h8).1 (F.nd o ho h8).2 (O.nd o ho)

theorem KeepU.cur (F : SchedOK (L := L) s0 t) (O : UsrOK (L := L) K s0 t) (h : KeepU st K s0 t x) :
    L.curW x = t := by
  unfold LawfulStore.curW
  rw [h.nd F O _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])]; exact F.cur

/-- A TCB field of `t` from offset 3328 on (not `STATE`) is kept by `KeepU`. -/
theorem KeepU.tcbF (F : SchedOK (L := L) s0 t) (O : UsrOK (L := L) K s0 t) (h : KeepU st K s0 t x) {k : U64}
    (h1 : 3328 < k.val) (h2 : k.val < 4096) (h8 : k.val % 8 = 0) :
    L.mem x (core.num.U64.wrapping_add t k) = L.mem s0 (core.num.U64.wrapping_add t k) :=
  h.mem (field_aligned F.tcb h2 h8) (iotw_field F.tcb h2 h1) (O.tf k (by omega) h2)

/-- **`SchedOK` carried to a `KeepU` state.** -/
theorem KeepU.sched (F : SchedOK (L := L) s0 t) (O : UsrOK (L := L) K s0 t) (h : KeepU st K s0 t x) :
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

/-- `KeepU` then a `KeepA` step. -/
theorem KeepU.keepA (h : KeepU st K s0 t x) (h' : KeepA (L := L) x t y) : KeepU st K s0 t y :=
  ⟨(h.1.trans h'.1).mono fun _ hb => by rcases hb with hb | hb; exact hb; exact Or.inl hb, h'.2⟩

/-- `KeepU` then writes of slot words only. -/
theorem KeepU.users (F : SchedOK (L := L) s0 t) (O : UsrOK (L := L) K s0 t) (h : KeepU st K s0 t x)
    (w : WritesIn st x y (UserW K)) : KeepU st K s0 t y := by
  have hn := F.nd layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
  refine ⟨(h.1.trans w).mono fun _ hb => by rcases hb with hb | hb; exact hb; exact Or.inr hb, ?_, ?_⟩
  · unfold LawfulStore.actionW
    rw [wi_node w, h.node, w.2.2 _ hn.1 (O.nd _ (by simp [layout.node.SCHED_ACTION])), ← h.node]
    exact h.2.1
  · have e : L.mem y (stA t) = L.mem x (stA t) :=
      w.2.2 _ (iotw_aligned F.tcb (Or.inr rfl)) (O.tf _ (by rw [st_val]; omega) (by rw [st_val]; omega))
    rw [e]; exact h.2.2

/-- **`finish`'s queue reads survive the invocation** (`KeepA.fin` with slot writes): the slot writes miss the
earliest timer's deadline word, the release head's SC word, and that SC's head / refill-time words. -/
theorem KeepU.fin (F : SchedOK (L := L) s0 t) (O : UsrOK (L := L) K s0 t) (Q : QOK (L := L) s0 t)
    (h : KeepU st K s0 t x)
    {R : U64 → Prop} (hnd : NoDue (L := L) s0)
    (htd : L.mem s0 (tmA (L := L) s0) ≠ 0#u64 →
      R (core.num.U64.wrapping_add (L.mem s0 (tmA (L := L) s0)) 3528#u64))
    (hrs : L.mem s0 (rhA (L := L) s0) ≠ 0#u64 → R (scA (L.mem s0 (rhA (L := L) s0))) ∧
      RdHead (L := L) R s0 (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0)))))
    (stm : L.mem s0 (tmA (L := L) s0) ≠ 0#u64 → ¬ UserW K (tdA (L.mem s0 (tmA (L := L) s0))))
    (srh : L.mem s0 (rhA (L := L) s0) ≠ 0#u64 → ¬ UserW K (scA (L.mem s0 (rhA (L := L) s0))) ∧
      ¬ UserW K (headA (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0))))) ∧
      ¬ UserW K (rtA (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0))))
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

end keepU

/-! ## `SwOK` across slot writes -/

section frameU
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} [L : LawfulStore st]
variable {K : KLayout} {T Cs Ω : Set U64} {x y : S} {c : U64} {zc : Nat}

section
variable (F : SwOK st T Cs Ω R W x c zc) (w : WritesIn st x y (fun b => IoPW st x b ∨ UserW K b))
  (hn : ∀ o : U64, o.val < 4288 → ¬ UserW K (L.nodeAt x (L.cpu x) o))
  (ht : ∀ t ∈ T, ∀ k : U64, 3328 < k.val → k.val < 4096 → ¬ UserW K (core.num.U64.wrapping_add t k))
  (ho : ∀ b ∈ Ω, ¬ UserW K b)
include F w hn

theorem SwOK.nodeU (o : U64) (ho' : o.val < 4288) (h8 : o.val % 8 = 0)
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
theorem SwOK.tcbU {t k : U64} (htT : t ∈ T) (hk : k.val < 4096) (h8 : k.val % 8 = 0) (hge : 3328 < k.val) :
    L.mem y (core.num.U64.wrapping_add t k) = L.mem x (core.num.U64.wrapping_add t k) := by
  refine w.2.2 _ (field_aligned (F.tp t htT) hk h8) ?_
  rintro ((⟨o, ho', e⟩ | hi) | hs)
  · exact node_ne_field F.np (by omega) htT (F.tp t htT) hk e.symm
  · exact iotw_tcb (F.tp _ F.cT) (F.tp t htT) hk hge hi
  · exact ht t htT k hge hk hs

omit hn in
include ho in
theorem SwOK.omU {b : U64} (hb : b ∈ Ω) : L.mem y b = L.mem x b := by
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
theorem SwOK.frameU : SwOK st T Cs Ω R W y c zc := by
  have hcur : L.curW y = L.curW x := F.nodeU w hn _ (by simp [layout.node.CUR_THREAD])
    (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
  have hcsc : L.mem y (L.nodeA y layout.node.CUR_SC) = L.mem x (L.nodeA x layout.node.CUR_SC) :=
    F.nodeU w hn _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  have htm : L.mem y (tmA (L := L) y) = L.mem x (tmA (L := L) x) :=
    F.nodeU w hn _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
      (by simp [layout.node.TIMER_MIN])
  have hrh : L.mem y (rhA (L := L) y) = L.mem x (rhA (L := L) x) :=
    F.nodeU w hn _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by simp [layout.node.RELEASE_HEAD])
  have hcs : ∀ t ∈ T, L.mem y (scA t) = L.mem x (scA t) := fun t htT =>
    F.tcbU w ht htT (k := 3464#u64) (by simp) (by simp) (by simp)
  have hmx : L.rmax y c = L.rmax x c := F.omU w ho (F.q.2.1 _ F.q.2.2.2.2 F.q.2.2.2.1)
  have wfE : RefillsWF st x c zc → RefillsWF st y c zc := fun h =>
    h.agree fun b hb hin => F.omU w ho (F.q.2.1 b hb hin)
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
          L.rhead x (L.mem x (scA (L.mem x (rhA (L := L) x)))) := F.omU w ho ho'
      have := (F.rs h0).2
      unfold RdHead at this ⊢
      rw [hb]; exact this
  · rw [hrh]
    intro h0
    rw [hcs _ (F.rh h0).1]; exact F.rh h0

end

end frameU

/-! ## User words miss the node, the TCB fields and the SC words -/

section regions
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}

theorem IoPre.user_none (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {b : U64} (h : UserW K b) :
    region K b = .none := (P.lay.user b h.2).1

theorem IoPre.node_notUser (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {o : U64} (ho : o.val < 4288) :
    ¬ UserW K (L.nodeAt s (L.cpu s) o) := fun hs => by
  have hq := P.user_none hs
  rw [P.lay.node _ _ (P.inNode o ho)] at hq; cases hq

theorem IoPre.tcb_notUser (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {t k : U64} (ht : K.heap t = some .tcb)
    (h1 : 224 ≤ k.val) (h2 : k.val < 4096) : ¬ UserW K (core.num.U64.wrapping_add t k) := fun hs => by
  have hq := P.user_none hs
  have := P.lay.tcbw t ht k h1 h2
  unfold fld at this
  rw [this] at hq; cases hq

theorem IoPre.sc_notUser (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {c : U64} {zb : Nat}
    (hc : K.heap c = some (.sc zb)) {b : U64} (hin : InSC c zb b) : ¬ UserW K b := fun hs => by
  have hq := P.user_none hs
  rw [P.lay.scw c zb hc b ⟨hin.1, hin.2⟩] at hq; cases hq

end regions

/-! ## The run -/

section run
variable {S : Type} {A : Type} (ar : machine.Arch A)

-- a64: not ported cnode_decode_trunc

theorem error_mrs_trunc (m : machine.Store S) (x : S) (t buf : U64) :
    syscall.error_mrs m x t buf .TruncatedMessage = ok (0#u64, x) := by
  unfold syscall.error_mrs; rfl

theorem dbg_idx : ∃ i : U64, syscall.DEBUG_MESSAGE_START + 1#u64 = ok i ∧ i.val < 512 := by
  have h6 : syscall.DEBUG_MESSAGE_START.val = 6 := by simp [syscall.DEBUG_MESSAGE_START]
  have h1 : (1#u64 : U64).val = 1 := by simp
  obtain ⟨v, hv, hvv⟩ := spec_ex_fd (U64.add_spec (x := syscall.DEBUG_MESSAGE_START) (y := 1#u64)
    (by rw [h6, h1]; simp [U64.max, U64.numBits]))
  refine ⟨v, hv, ?_⟩
  omega

end run

section g
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]

-- a64: not ported syscall.reply_error.guard_trunc

end g

section trun
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable {K : KLayout}

-- a64: not ported truncRun

end trun

/-! ## The block on the guarded store, and `FinOK` -/

section blk
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}

-- a64: not ported truncAcc

-- a64: not ported truncFin


end blk

end Fl4ProofsA64.P2.PathObl
